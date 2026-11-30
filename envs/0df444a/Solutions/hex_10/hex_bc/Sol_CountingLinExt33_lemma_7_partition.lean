-- Prove2me | solution 1 for CountingLinExt33.lemma_7_partition
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:50:49.760048+00:00
-- url     : https://prove2.me/submissions/3443b821-b90a-4041-8836-8f2a94f620f2

import Mathlib
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

section


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace CLEDPAudit

abbrev Block (n : ℕ) := Fin n × Finset (Fin n)

def ground {n : ℕ} (b : Block n) : Finset (Fin n) := insert b.1 b.2

def BlockValid {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n) (b : Block n) : Prop :=
  b.1 ∈ C ∧ b.2 ⊆ C ∧ b.1 ∉ b.2 ∧ b.2.Nonempty ∧ b.2.card ≤ 5 ∧
    ∀ v ∈ b.2, f v = b.1 ∨ f b.1 = v

noncomputable def badLeaves {n : ℕ} (f : Fin n → Fin n) (b : Block n) : ℕ := by
  classical
  exact (b.2.filter (fun v => f v ≠ b.1)).card

def separated {n : ℕ} (S : Finset (Block n)) : Prop :=
  ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (ground b) (ground c)

def usefulPack {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n) (S : Finset (Block n)) : Prop :=
  (∀ b ∈ S, BlockValid C f b) ∧ separated S

theorem ground_nonempty {n : ℕ} (b : Block n) : (ground b).Nonempty :=
  ⟨b.1,Finset.mem_insert_self _ _⟩

theorem ground_subset {n : ℕ} {C : Finset (Fin n)} {f : Fin n → Fin n} {b : Block n}
    (hb : BlockValid C f b) : ground b ⊆ C := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hb.1
  · exact hb.2.1 hx

theorem block_of_valid {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} (hf : IsStarMap G C f) {b : Block n} (hb : BlockValid C f b) :
    IsStarBlock G (ground b) := by
  obtain ⟨hc,hsub,hnot,hn,hcap,hlabels⟩ := hb
  have hcard : (ground b).card = b.2.card + 1 := Finset.card_insert_of_notMem hnot
  refine ⟨by rw [hcard]; have := Finset.card_pos.mpr hn; omega,
          by rw [hcard]; omega, b.1, Finset.mem_insert_self _ _, ?_⟩
  intro v hv hne
  obtain hleaf := (Finset.mem_insert.mp hv).resolve_left hne
  rcases hlabels v hleaf with he | he
  · have hAdj := (hf.1 v (hsub hleaf)).2.1
    rw [he] at hAdj
    exact G.adj_symm hAdj
  · have hAdj := (hf.1 b.1 hc).2.1
    rw [he] at hAdj
    exact hAdj

theorem partition_of_pack {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {S : Finset (Block n)} (hf : IsStarMap G C f)
    (hS : usefulPack C f S) (hcover : S.biUnion ground = C) :
    IsStarPartition G C (S.image ground) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hT
    exact block_of_valid hf (hS.1 b hb)
  · intro U hU V hV hne
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hV
    exact hS.2 b hb c hc (fun h => hne (congrArg ground h))
  · ext v
    rw [←hcover]
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨T,⟨b,hb,rfl⟩,hv⟩
      exact ⟨b,hb,hv⟩
    · rintro ⟨b,hb,hv⟩
      exact ⟨ground b,⟨b,hb,rfl⟩,hv⟩

end CLEDPAudit

end

section


namespace CLEDPAudit

/-- Over the feasible elements, first maximize coverage and then minimize
the secondary cost without changing the maximal coverage. -/
theorem select_lex_pack {α : Type*} [Fintype α]
    (feasible : α → Prop) (cover bad : α → ℕ) (hinit : ∃ a, feasible a) :
    ∃ a, feasible a ∧ (∀ b, feasible b → cover b ≤ cover a) ∧
      (∀ b, feasible b → cover b = cover a → bad a ≤ bad b) := by
  classical
  let candidates : Finset α := Finset.univ.filter feasible
  have mem_candidates (b : α) : b ∈ candidates ↔ feasible b := by simp [candidates]
  obtain ⟨x, hx⟩ := hinit
  have hne : candidates.Nonempty := ⟨x, (mem_candidates _).mpr hx⟩
  obtain ⟨a, ha, haMax⟩ := Finset.exists_max_image candidates cover hne
  let ties := candidates.filter (fun b => cover b = cover a)
  have hties : ties.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨winner, hw, hwMin⟩ := Finset.exists_min_image ties bad hties
  obtain ⟨hwFeas, hwCover⟩ := Finset.mem_filter.mp hw
  refine ⟨winner, (mem_candidates _).mp hwFeas, ?_, ?_⟩
  · intro b hb
    rw [hwCover]
    exact haMax b ((mem_candidates _).mpr hb)
  · intro b hb hbCover
    exact hwMin b (Finset.mem_filter.mpr ⟨(mem_candidates _).mpr hb, hbCover.trans hwCover⟩)

end CLEDPAudit

end

section


open scoped BigOperators

namespace CLEDPAudit

noncomputable def totalBad {n : ℕ} (f : Fin n → Fin n) (S : Finset (Block n)) : ℕ :=
  ∑ b ∈ S, badLeaves f b

theorem useful_insert {n : ℕ} {C : Finset (Fin n)} {f : Fin n → Fin n}
    {S : Finset (Block n)} (hs : usefulPack C f S) {b : Block n} (hb : BlockValid C f b)
    (hx : Disjoint (ground b) (S.biUnion ground)) :
    usefulPack C f (insert b S) := by
  classical
  have inc (c : Block n) (hc : c ∈ S) : ground c ⊆ S.biUnion ground :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨c,hc,hx⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact hb
    · exact hs.1 c hc
  · intro c hc e he hne
    rcases Finset.mem_insert.mp hc with hcb|hc
    · subst c
      rcases Finset.mem_insert.mp he with heb|he
      · exact (hne heb.symm).elim
      · exact hx.mono_right (inc e he)
    · rcases Finset.mem_insert.mp he with heb|he
      · subst e
        exact (hx.mono_right (inc c hc)).symm
      · exact hs.2 c hc e he hne

theorem erase_ground_split {n : ℕ} {S : Finset (Block n)} {b : Block n} (hb : b ∈ S) :
    S.biUnion ground = (S.erase b).biUnion ground ∪ ground b := by
  classical
  nth_rw 1 [← Finset.insert_erase hb]
  exact Finset.biUnion_insert.trans (Finset.union_comm _ _)

theorem erase_ground_disjoint {n : ℕ} {S : Finset (Block n)} {b : Block n}
    (hs : separated S) (hb : b ∈ S) :
    Disjoint ((S.erase b).biUnion ground) (ground b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hxb
  obtain ⟨c,hc,hxc⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hcne,hcS⟩ := Finset.mem_erase.mp hc
  exact Finset.disjoint_left.mp (hs c hcS b hb hcne) hxc hxb

theorem replace_pack {n : ℕ} {C : Finset (Fin n)} {f : Fin n → Fin n}
    {S : Finset (Block n)} (hs : usefulPack C f S) {b : Block n} (hb : b ∈ S)
    {v : Fin n} (hv : v ∉ S.biUnion ground) (T : Finset (Block n))
    (ht : usefulPack C f T) (htsub : T.biUnion ground ⊆ insert v (ground b)) :
    ∃ U : Finset (Block n), usefulPack C f U ∧
      U.biUnion ground = (S.erase b).biUnion ground ∪ T.biUnion ground ∧
      totalBad f U + badLeaves f b = totalBad f S + totalBad f T := by
  classical
  let R := S.erase b
  have hrdisj : Disjoint (R.biUnion ground) (T.biUnion ground) := by
    apply Finset.disjoint_left.mpr
    intro x hxr hxt
    rcases Finset.mem_insert.mp (htsub hxt) with rfl | hxb
    · apply hv
      obtain ⟨c,hc,hmem⟩ := Finset.mem_biUnion.mp hxr
      exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_of_mem_erase hc,hmem⟩
    · exact Finset.disjoint_left.mp (erase_ground_disjoint hs.2 hb) hxr hxb
  have hRT : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro c hcr hct
    obtain ⟨x,hx⟩ := ground_nonempty c
    exact Finset.disjoint_left.mp hrdisj
      (Finset.mem_biUnion.mpr ⟨c,hcr,hx⟩) (Finset.mem_biUnion.mpr ⟨c,hct,hx⟩)
  refine ⟨R∪T, ⟨?_, ?_⟩, Finset.union_biUnion, ?_⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hc|hc
    · exact hs.1 c (Finset.mem_of_mem_erase hc)
    · exact ht.1 c hc
  · intro c hc e he hne
    have between (u w : Block n) (hu : u ∈ R) (hw : w ∈ T) :
        Disjoint (ground u) (ground w) :=
      hrdisj.mono (fun _ hx => Finset.mem_biUnion.mpr ⟨u,hu,hx⟩)
                  (fun _ hx => Finset.mem_biUnion.mpr ⟨w,hw,hx⟩)
    rcases Finset.mem_union.mp hc with hc|hc <;> rcases Finset.mem_union.mp he with he|he
    · exact hs.2 c (Finset.mem_of_mem_erase hc) e (Finset.mem_of_mem_erase he) hne
    · exact between c e hc he
    · exact (between e c he hc).symm
    · exact ht.2 c hc e he hne
  · unfold totalBad
    rw [Finset.sum_union hRT]
    have h : (∑ x ∈ R, badLeaves f x) + badLeaves f b = ∑ x ∈ S, badLeaves f x :=
      Finset.sum_erase_add S (badLeaves f) hb
    omega

end CLEDPAudit

end

section


namespace CLEDPAudit

private theorem replace_single_block {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (b : Block n) (hb : BlockValid C f b) (S : Finset (Fin n)) (hS : ground b = S) :
    ∃ T : Finset (Block n), usefulPack C f T ∧ T.biUnion ground = S := by
  classical
  refine ⟨{b}, ⟨?_, ?_⟩, ?_⟩
  · simpa using hb
  · simp [separated]
  · simpa using hS

private theorem replace_two_blocks {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (a b : Block n) (ha : BlockValid C f a) (hb : BlockValid C f b)
    (hsep : Disjoint (ground a) (ground b))
    (S : Finset (Fin n)) (hS : ground a ∪ ground b = S) :
    ∃ T : Finset (Block n), usefulPack C f T ∧ T.biUnion ground = S := by
  classical
  refine ⟨{a, b}, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ha
    · obtain rfl := Finset.mem_singleton.mp hc
      exact hb
  · intro u hu w hw hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hsep
    · exact hsep.symm
    · exact False.elim (hne rfl)
  · simpa [Finset.biUnion_insert] using hS

theorem incoming_pair_valid {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (v : Fin n) (hv : v ∈ C) (hz : f v ∈ C) (hne : f v ≠ v) :
    BlockValid C f (f v, {v}) := by
  refine ⟨hz, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hv
  · simpa using hne
  · simp
  · simp
  · intro w hw
    have h : w = v := Finset.mem_singleton.mp hw
    exact Or.inl (congrArg f h)

theorem center_star_replacement {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (b : Block n) (hb : BlockValid C f b) (v : Fin n) (hv : v ∈ C)
    (hnew : v ∉ ground b) (hz : f v = b.1) (hcap : b.2.card < 5) :
    ∃ T : Finset (Block n), usefulPack C f T ∧ T.biUnion ground = insert v (ground b) := by
  classical
  obtain ⟨hc,hsub,hnc,_,_,harc⟩ := hb
  have hnc' : b.1 ≠ v := fun h => hnew (h ▸ Finset.mem_insert_self _ _)
  have hnl : v ∉ b.2 := fun h => hnew (Finset.mem_insert_of_mem h)
  let a : Block n := (b.1, insert v b.2)
  have ha : BlockValid C f a := by
    refine ⟨hc, Finset.insert_subset_iff.mpr ⟨hv,hsub⟩, ?_, ?_, ?_, ?_⟩
    · simp [a, hnc', hnc]
    · exact ⟨v, Finset.mem_insert_self _ _⟩
    · change (insert v b.2).card ≤ 5
      rw [Finset.card_insert_of_notMem hnl]
      omega
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl hz
      · exact harc w hw
  apply replace_single_block C f a ha
  exact Finset.insert_comm _ _ _

/-- Replace a star hit at one of its leaves by stars covering the old block and the new vertex. -/
theorem leaf_star_replacement {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (b : Block n) (hb : BlockValid C f b) (v : Fin n) (hv : v ∈ C)
    (hnew : v ∉ ground b) (hz : f v ∈ b.2) :
    ∃ T : Finset (Block n), usefulPack C f T ∧ T.biUnion ground = insert v (ground b) := by
  classical
  obtain ⟨hc,hsub,hnc,_,hcap,harc⟩ := hb
  have hnv_c : v ≠ b.1 := fun h => hnew (h.symm ▸ Finset.mem_insert_self _ _)
  have hnv_l : v ∉ b.2 := fun h => hnew (Finset.mem_insert_of_mem h)
  have hnc_z : b.1 ≠ f v := fun h => hnc (h.symm ▸ hz)
  have hnv_z : v ≠ f v := fun h => hnv_l (h.symm ▸ hz)
  by_cases hremaining : (b.2.erase (f v)).Nonempty
  · let a : Block n := (b.1, b.2.erase (f v))
    let p : Block n := (f v, {v})
    have ha : BlockValid C f a := by
      refine ⟨hc, (Finset.erase_subset _ _).trans hsub,
        fun h => hnc (Finset.mem_of_mem_erase h), hremaining,
        (Finset.card_le_card (Finset.erase_subset _ _)).trans hcap, ?_⟩
      intro w hw
      exact harc w (Finset.mem_of_mem_erase hw)
    have hp : BlockValid C f p := incoming_pair_valid C f v hv (hsub hz) hnv_z.symm
    have hsep : Disjoint (ground a) (ground p) := by
      refine Finset.disjoint_left.mpr ?_
      intro w hwA hwP
      change w ∈ insert (f v) {v} at hwP
      rcases Finset.mem_insert.mp hwP with hw | hw
      · subst w
        simpa [a, ground, hnc_z.symm] using hwA
      · obtain rfl := Finset.mem_singleton.mp hw
        have hsub' : ground a ⊆ ground b := Finset.insert_subset_insert _ (Finset.erase_subset _ _)
        exact hnew (hsub' hwA)
    apply replace_two_blocks C f a p ha hp hsep
    ext w
    simp only [a, p, ground, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases hw : w = f v
    · subst w
      simp [hz]
    · simp only [hw, false_or, not_false_eq_true, true_and]
      tauto
  · have hsingle : b.2 = {f v} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        by_contra hne
        exact hremaining ⟨w, Finset.mem_erase.mpr ⟨hne,hw⟩⟩
      · intro hw
        subst w
        exact hz
    let a : Block n := (f v, {b.1, v})
    have ha : BlockValid C f a := by
      refine ⟨hsub hz, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hv⟩
      · simp [a, hnc_z.symm, hnv_z.symm]
      · exact ⟨b.1,Finset.mem_insert_self _ _⟩
      · change (insert b.1 ({v} : Finset (Fin n))).card ≤ 5
        simp [Finset.card_insert_of_notMem, hnv_c.symm]
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (harc (f v) hz).elim Or.inr Or.inl
        · obtain rfl := Finset.mem_singleton.mp hw
          exact Or.inl rfl
    apply replace_single_block C f a ha
    ext w
    simp only [a, ground, hsingle, Finset.mem_insert, Finset.mem_singleton]
    tauto

end CLEDPAudit

end

section


open CountingLinExt33

namespace CLEDPAudit

/-- At a full center, the source map's fibre bound provides a mismatched
leaf. Replace it with the uncovered vertex already assigned to this center
by the source map. -/
theorem saturated_star_replacement {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (hf : IsStarMap G C f) (b : Block n) (hb : BlockValid C f b)
    (v : Fin n) (hv : v ∈ C) (hnew : v ∉ ground b) (hz : f v = b.1) (hcap : b.2.card = 5) :
    ∃ w ∈ b.2, ∃ d : Block n, BlockValid C f d ∧
      ground d = insert v ((ground b).erase w) ∧ badLeaves f d + 1 = badLeaves f b := by
  classical
  obtain ⟨hc, hsub, hnc, _, _, harc⟩ := hb
  have hvl : v ∉ b.2 := fun h => hnew (Finset.mem_insert_of_mem h)
  have hvc : v ≠ b.1 := fun h => hnew (h.symm ▸ Finset.mem_insert_self _ _)
  have hwrong : ∃ w ∈ b.2, f w ≠ b.1 := by
    by_contra hn
    have hleaves : insert v b.2 ⊆ C.filter (fun z => f z = b.1) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with he | hw
      · subst w
        exact Finset.mem_filter.mpr ⟨hv, hz⟩
      · have h := not_not.mp (fun hw' => hn ⟨w, hw, hw'⟩)
        exact Finset.mem_filter.mpr ⟨hsub hw, h⟩
    have hsize := Finset.card_le_card hleaves
    rw [Finset.card_insert_of_notMem hvl, hcap] at hsize
    have hfibre := hf.2 b.1 hc
    omega
  obtain ⟨w, hw, hbad⟩ := hwrong
  let d : Block n := (b.1, insert v (b.2.erase w))
  have hd : BlockValid C f d := by
    refine ⟨hc, Finset.insert_subset_iff.mpr ⟨hv, (Finset.erase_subset _ _).trans hsub⟩,
      ?_, ⟨v, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hvc h.symm
      · exact hnc (Finset.mem_of_mem_erase h)
    · change (insert v (b.2.erase w)).card ≤ 5
      rw [Finset.card_insert_of_notMem (fun h => hvl (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hw, hcap]
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · subst x
        exact Or.inl hz
      · exact harc x (Finset.mem_of_mem_erase h)
  have hg : ground d = insert v ((ground b).erase w) := by
    ext x
    simp only [d, ground, Finset.mem_insert, Finset.mem_erase]
    by_cases hx : x = w
    · subst x
      have hwb : w ≠ b.1 := fun h => hnc (h ▸ hw)
      have hwv : w ≠ v := fun h => hvl (h ▸ hw)
      simp [hwb, hwv]
    · simp [hx]
      tauto
  have hfilter : (insert v (b.2.erase w)).filter (fun z => f z ≠ b.1) =
      (b.2.filter (fun z => f z ≠ b.1)).erase w := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨he | ⟨hxw, hx⟩, hbad'⟩
      · subst x
        exact False.elim (hbad' hz)
      · exact ⟨hxw, hx, hbad'⟩
    · rintro ⟨hxw, hx, hbad'⟩
      exact ⟨Or.inr ⟨hxw, hx⟩, hbad'⟩
  refine ⟨w, hw, d, hd, hg, ?_⟩
  simp only [badLeaves, d, hfilter]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hw,hbad⟩)

end CLEDPAudit

end

section


open CountingLinExt33

namespace CLEDPAudit

theorem optimum_star_pack_covers {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (f : Fin n → Fin n) (hf : IsStarMap G C f)
    (hsat : ∀ (b : Block n), BlockValid C f b → ∀ v ∈ C,
      v ∉ ground b → f v = b.1 → b.2.card = 5 →
      ∃ w ∈ b.2, ∃ d : Block n, BlockValid C f d ∧
        ground d = insert v ((ground b).erase w) ∧ badLeaves f d + 1 = badLeaves f b) :
    ∃ blocks : Finset (Finset (Fin n)), IsStarPartition G C blocks := by
  classical
  let feasible := usefulPack C f
  let cover := fun S : Finset (Block n) => (S.biUnion ground).card
  obtain ⟨S,hS,hmax,hmin⟩ := select_lex_pack feasible cover (totalBad f)
    ⟨∅, by simp [feasible,usefulPack,separated]⟩
  have hS' : usefulPack C f S := hS
  refine ⟨S.image ground, partition_of_pack hf hS' ?_⟩
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨b,hb,hxb⟩ := Finset.mem_biUnion.mp hx
    exact ground_subset (hS'.1 b hb) hxb
  · intro v hv
    by_contra hnew
    obtain ⟨hz, _, hne⟩ := hf.1 v hv
    by_cases hzcover : f v ∈ S.biUnion ground
    · obtain ⟨b,hb,hzb⟩ := Finset.mem_biUnion.mp hzcover
      have hvb : v ∉ ground b := fun h => hnew (Finset.mem_biUnion.mpr ⟨b,hb,h⟩)
      have grow (T : Finset (Block n)) (ht : usefulPack C f T)
          (hT : T.biUnion ground = insert v (ground b)) : False := by
        obtain ⟨U,hU,hUc,_⟩ := replace_pack hS' hb hnew T ht (by rw [hT])
        have hcover : U.biUnion ground = insert v (S.biUnion ground) := by
          rw [hUc,hT,erase_ground_split hb]
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hn := hmax U hU
        change (U.biUnion ground).card ≤ (S.biUnion ground).card at hn
        rw [hcover,Finset.card_insert_of_notMem hnew] at hn
        omega
      rcases Finset.mem_insert.mp hzb with hcenter | hleaf
      · by_cases hcap : b.2.card < 5
        · obtain ⟨T,ht,hT⟩ := center_star_replacement C f b (hS'.1 b hb) v hv hvb hcenter hcap
          exact grow T ht hT
        · have hcap' : b.2.card = 5 := by have := (hS'.1 b hb).2.2.2.2.1; omega
          obtain ⟨w,hw,d,hd,hdcover,hdbad⟩ := hsat b (hS'.1 b hb) v hv hvb hcenter hcap'
          let T : Finset (Block n) := {d}
          have ht : usefulPack C f T := by simp [T,usefulPack,separated,hd]
          have hT : T.biUnion ground = insert v ((ground b).erase w) := by simpa [T] using hdcover
          have hTsub : T.biUnion ground ⊆ insert v (ground b) := by
            rw [hT]
            intro y hy
            simp only [Finset.mem_insert] at hy ⊢
            exact hy.imp_right Finset.mem_of_mem_erase
          obtain ⟨U,hU,hUc,hUbad⟩ := replace_pack hS' hb hnew T ht hTsub
          have hwb : w ∈ ground b := Finset.mem_insert_of_mem hw
          have hwS : w ∈ S.biUnion ground := Finset.mem_biUnion.mpr ⟨b,hb,hwb⟩
          have hwR : w ∉ (S.erase b).biUnion ground :=
            fun hwErase => Finset.disjoint_left.mp (erase_ground_disjoint hS'.2 hb) hwErase hwb
          have hvw : v ≠ w := fun h => hnew (h.symm ▸ hwS)
          have hcover : U.biUnion ground = insert v ((S.biUnion ground).erase w) := by
            rw [hUc,hT,erase_ground_split hb]
            ext y
            by_cases he : y = w
            · subst y
              simp [hwR,hvw.symm]
            · simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase,he,true_and,not_false_eq_true]
              tauto
          have hvErase : v ∉ (S.biUnion ground).erase w := fun h => hnew (Finset.mem_of_mem_erase h)
          have hequal : cover U = cover S := by
            change (U.biUnion ground).card = (S.biUnion ground).card
            rw [hcover,Finset.card_insert_of_notMem hvErase,Finset.card_erase_of_mem hwS]
            have hp := Finset.card_pos.mpr ⟨w,hwS⟩
            omega
          have hle := hmin U hU hequal
          have hsum : totalBad f T = badLeaves f d := by simp [T,totalBad]
          omega
      · obtain ⟨T,ht,hT⟩ := leaf_star_replacement C f b (hS'.1 b hb) v hv hvb hleaf
        exact grow T ht hT
    · let b : Block n := (f v,{v})
      have hvalid : BlockValid C f b := incoming_pair_valid C f v hv hz hne
      have hdis : Disjoint (ground b) (S.biUnion ground) := by
        apply Finset.disjoint_left.mpr
        intro y hy
        have hy' : y = f v ∨ y = v := by simpa [b,ground] using hy
        rcases hy' with rfl|rfl
        · exact hzcover
        · exact hnew
      have hu := useful_insert hS' hvalid hdis
      have hn := hmax (insert b S) hu
      change ((insert b S).biUnion ground).card ≤ (S.biUnion ground).card at hn
      rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdis] at hn
      have hp := Finset.card_pos.mpr (ground_nonempty b)
      omega

#print axioms optimum_star_pack_covers
end CLEDPAudit

end

open CountingLinExt33

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (hf : IsStarMap G C f) :
    ∃ blocks : Finset (Finset (Fin n)), IsStarPartition G C blocks :=
  CLEDPAudit.optimum_star_pack_covers G C f hf
    (fun b hb v hv hfresh hcenter hcap =>
      CLEDPAudit.saturated_star_replacement G C f hf b hb v hv hfresh hcenter hcap)
