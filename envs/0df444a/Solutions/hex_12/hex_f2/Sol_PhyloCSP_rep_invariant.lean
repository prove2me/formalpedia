-- Prove2me | solution 1 for PhyloCSP.rep_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:44:27.28984+00:00
-- url     : https://prove2.me/submissions/4360c62d-d6b0-4396-9720-1e6cba869827

import Mathlib
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_a8.hex_24.Def_PhyloCSP_IsConvexOrder
import Definitions.hex_6a.hex_72.Def_PhyloCSP_ruleZ
import Theorems.hex_16.hex_18.Thm_PhyloCSP_Supplement_theorem_9_5
import Theorems.hex_7d.hex_44.Thm_PhyloCSP_lemma_9_6

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.RIAux

/-! ### The ultrametric `mm` (position of first difference) on the concrete Fraïssé limit -/

/-- Position of the first difference of two leaves (`⊤` iff they are equal). -/
def mm (a b : Z) : WithTop ℚ := (symmDiff (zSet a) (zSet b)).min

lemma zSet_inj {a b : Z} : zSet a = zSet b ↔ a = b := Iff.rfl

lemma mm_comm (a b : Z) : mm a b = mm b a := by
  unfold mm; rw [symmDiff_comm]

lemma le_mm_iff {a b : Z} {ρ : WithTop ℚ} :
    ρ ≤ mm a b ↔ ∀ q : ℚ, (q : WithTop ℚ) < ρ → (q ∈ zSet a ↔ q ∈ zSet b) := by
  unfold mm
  rw [Finset.le_min_iff]
  constructor
  · intro h q hq
    by_contra hne
    have hmem : q ∈ symmDiff (zSet a) (zSet b) := by
      rw [Finset.mem_symmDiff]; tauto
    exact absurd (h q hmem) (not_le.mpr hq)
  · intro h q hq
    by_contra hlt
    have := h q (lt_of_not_ge hlt)
    rw [Finset.mem_symmDiff] at hq; tauto

lemma coe_lt_mm_iff {a b : Z} {q : ℚ} :
    (q : WithTop ℚ) < mm a b ↔ ∀ p : ℚ, p ≤ q → (p ∈ zSet a ↔ p ∈ zSet b) := by
  unfold mm
  constructor
  · intro h p hp
    by_contra hne
    have hmem : p ∈ symmDiff (zSet a) (zSet b) := by
      rw [Finset.mem_symmDiff]; tauto
    have h2 := Finset.min_le hmem
    have : (q : WithTop ℚ) < p := lt_of_lt_of_le h h2
    exact absurd (WithTop.coe_lt_coe.mp this) (not_lt.mpr hp)
  · intro h
    by_contra hle
    rw [not_lt] at hle
    have hne : (symmDiff (zSet a) (zSet b)).min ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hmem := Finset.mem_of_min hm.symm
    have hmq : m ≤ q := WithTop.coe_le_coe.mp (hm ▸ hle)
    have := h m hmq
    rw [Finset.mem_symmDiff] at hmem; tauto

lemma mm_eq_top_iff {a b : Z} : mm a b = ⊤ ↔ a = b := by
  unfold mm
  rw [Finset.min_eq_top]
  constructor
  · intro h
    have h' : symmDiff (zSet a) (zSet b) = ⊥ := h
    exact (symmDiff_eq_bot.mp h' : zSet a = zSet b)
  · intro h; subst h; simp

lemma mm_self (a : Z) : mm a a = ⊤ := mm_eq_top_iff.mpr rfl

lemma exists_pos {a b : Z} (h : a ≠ b) : ∃ q : ℚ, mm a b = q := by
  have : mm a b ≠ ⊤ := fun h' => h (mm_eq_top_iff.mp h')
  exact WithTop.ne_top_iff_exists.mp this |>.imp fun q hq => hq.symm

lemma mm_ultra (a b c : Z) : min (mm a b) (mm b c) ≤ mm a c := by
  rw [le_mm_iff]
  intro q hq
  have h1 := (le_mm_iff.mp (le_refl (mm a b))) q (lt_of_lt_of_le hq (min_le_left _ _))
  have h2 := (le_mm_iff.mp (le_refl (mm b c))) q (lt_of_lt_of_le hq (min_le_right _ _))
  exact h1.trans h2

/-- At the position of first difference exactly one leaf contains it. -/
lemma pos_mem {a b : Z} {q : ℚ} (h : mm a b = q) : (q ∈ zSet a ↔ q ∉ zSet b) := by
  have hm : q ∈ symmDiff (zSet a) (zSet b) := Finset.mem_of_min h
  rw [Finset.mem_symmDiff] at hm; tauto

lemma pos_below {a b : Z} {q : ℚ} (h : mm a b = q) : ∀ p : ℚ, p < q → (p ∈ zSet a ↔ p ∈ zSet b) :=
  fun p hp => (le_mm_iff.mp (le_of_eq h.symm)) p (WithTop.coe_lt_coe.mpr hp)

lemma mm_eq_of {a b : Z} {q : ℚ} (hb : ∀ p : ℚ, p < q → (p ∈ zSet a ↔ p ∈ zSet b))
    (hq : q ∈ zSet a ↔ q ∉ zSet b) : mm a b = q := by
  apply le_antisymm
  · unfold mm
    apply Finset.min_le
    rw [Finset.mem_symmDiff]; tauto
  · rw [le_mm_iff]
    intro p hp; exact hb p (WithTop.coe_lt_coe.mp hp)

lemma leafJoin_eq (a b : Z) :
    leafJoin (zSet a) (zSet b) = (mm a b, (zSet a).filter (fun q : ℚ => (q : WithTop ℚ) < mm a b)) :=
  rfl

lemma filter_eq_of_le {a b : Z} {ρ : WithTop ℚ} (h : ρ ≤ mm a b) :
    (zSet a).filter (fun q : ℚ => (q : WithTop ℚ) < ρ) = (zSet b).filter (fun q : ℚ => (q : WithTop ℚ) < ρ) := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(le_mm_iff.mp h q h2).mp h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(le_mm_iff.mp h q h2).mpr h1, h2⟩

lemma leafJoin_comm (a b : Z) : leafJoin (zSet a) (zSet b) = leafJoin (zSet b) (zSet a) := by
  rw [leafJoin_eq, leafJoin_eq, mm_comm b a, filter_eq_of_le (le_refl (mm a b))]

lemma leafJoin_eq_iff {a b a' b' : Z} :
    leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') ↔
      mm a b = mm a' b' ∧ mm a b ≤ mm a a' := by
  rw [leafJoin_eq, leafJoin_eq, Prod.ext_iff]
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [le_mm_iff]
    intro q hq
    have hq' : (q : WithTop ℚ) < mm a' b' := h1 ▸ hq
    have := congrArg (fun s : Finset ℚ => q ∈ s) h2
    simp only [Finset.mem_filter, eq_iff_iff] at this
    constructor
    · intro hm; exact (this.mp ⟨hm, hq⟩).1
    · intro hm; exact (this.mpr ⟨hm, hq'⟩).1
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← h1]; exact filter_eq_of_le h2

/-! ### Cones -/

/-- The child cone of `a` at the branchpoint `a ∨ b`. -/
def cone (a b : Z) : Set Z := {z | mm a b < mm a z}

lemma mem_cone_iff {a b z : Z} {q : ℚ} (h : mm a b = q) :
    z ∈ cone a b ↔ ∀ p : ℚ, p ≤ q → (p ∈ zSet a ↔ p ∈ zSet z) := by
  show mm a b < mm a z ↔ _
  rw [h, coe_lt_mm_iff]

lemma self_mem_cone {a b : Z} (h : a ≠ b) : a ∈ cone a b := by
  show mm a b < mm a a
  rw [mm_self]; exact lt_top_iff_ne_top.mpr (fun h' => h (mm_eq_top_iff.mp h'))

lemma mm_of_cones {a b z w : Z} (hz : z ∈ cone a b) (hw : w ∈ cone b a) (h : a ≠ b) :
    mm z w = mm a b := by
  obtain ⟨q, hq⟩ := exists_pos h
  have hz' := (mem_cone_iff hq).mp hz
  have hw' := (mem_cone_iff (by rw [mm_comm]; exact hq)).mp hw
  rw [hq]
  apply mm_eq_of
  · intro p hp
    rw [← hz' p hp.le, ← hw' p hp.le]; exact pos_below hq p hp
  · rw [← hz' q le_rfl, ← hw' q le_rfl]; exact pos_mem hq

lemma lt_mm_of_cone {a b z z' : Z} (hz : z ∈ cone a b) (hz' : z' ∈ cone a b) :
    mm a b < mm z z' := by
  have h1 : mm a b < mm a z := hz
  have h2 : mm a b < mm a z' := hz'
  have := mm_ultra z a z'
  rw [mm_comm z a] at this
  exact lt_of_lt_of_le (lt_min h1 h2) this

lemma cone_disj {a b z : Z} (h : a ≠ b) (hz : z ∈ cone a b) (hz' : z ∈ cone b a) : False := by
  have := mm_of_cones hz hz' h
  rw [mm_self] at this
  exact h (mm_eq_top_iff.mp this.symm)

lemma ne_of_cones {a b z w : Z} (h : a ≠ b) (hz : z ∈ cone a b) (hw : w ∈ cone b a) : z ≠ w := by
  rintro rfl; exact cone_disj h hz hw

/-- The rooted triplet relation in terms of `mm`. -/
lemma fraisse_iff (A B E : Z) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ mm A B < mm B E := by
  unfold fraisseRel
  rw [decide_eq_true_iff]
  show (A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ VtxLt (leafJoin (zSet B) (zSet E)) (leafJoin (zSet A) (zSet B)) ∧
    leafJoin (zSet A) (zSet B) = leafJoin (zSet A) (zSet E)) ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4, _⟩
    refine ⟨h1, h2, h3, ?_⟩
    have := h4.1
    rw [leafJoin_eq, leafJoin_eq] at this
    exact this
  · rintro ⟨h1, h2, h3, h4⟩
    have hAE : mm A B = mm A E := by
      have u1 := mm_ultra A B E
      have u2 := mm_ultra A E B
      rw [mm_comm E B] at u2
      rcases lt_or_ge (mm A B) (mm A E) with hlt | hge
      · exfalso
        have : mm A B < min (mm A E) (mm B E) := lt_min hlt h4
        exact absurd (lt_of_lt_of_le this u2) (lt_irrefl _)
      · exact le_antisymm (le_trans (le_min le_rfl h4.le) u1) hge
    refine ⟨h1, h2, h3, ⟨?_, ?_⟩, ?_⟩
    · rw [leafJoin_eq, leafJoin_eq]; exact h4
    · rw [leafJoin_eq, leafJoin_eq]
      simp only
      rw [Finset.filter_filter]
      have : (zSet B).filter (fun q : ℚ => (q : WithTop ℚ) < mm B E ∧ (q : WithTop ℚ) < mm A B) =
          (zSet B).filter (fun q : ℚ => (q : WithTop ℚ) < mm A B) := by
        apply Finset.filter_congr
        intro q _
        exact ⟨fun h => h.2, fun h => ⟨lt_trans h h4, h⟩⟩
      rw [this, filter_eq_of_le (le_of_eq (mm_comm A B))]
    · rw [leafJoin_eq, leafJoin_eq, hAE]


lemma mem_cone_iff_fraisse {a b z : Z} (h : a ≠ b) :
    z ∈ cone a b ↔ z = a ∨ fraisseRel b a z = true := by
  rw [fraisse_iff]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · right
      have hzb : b ≠ z := by
        rintro rfl
        have : mm a b < mm a b := hz
        exact lt_irrefl _ this
      refine ⟨h.symm, hzb, Ne.symm hza, ?_⟩
      rw [mm_comm b a]; exact hz
  · rintro (rfl | ⟨_, _, _, h4⟩)
    · exact self_mem_cone h
    · show mm a b < mm a z
      rw [mm_comm a b]; exact h4

lemma mem_cone_of_vertex {a b a' b' : Z} (hab : a ≠ b) (hab' : a' ≠ b')
    (hv : leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b')) :
    (a' ∈ cone a b ∧ b' ∈ cone b a) ∨ (a' ∈ cone b a ∧ b' ∈ cone a b) := by
  obtain ⟨h1, h2⟩ := leafJoin_eq_iff.mp hv
  obtain ⟨q, hq⟩ := exists_pos hab
  have hq' : mm a' b' = q := h1 ▸ hq
  have hba : mm b a = q := by rw [mm_comm]; exact hq
  have agree_a' : ∀ p : ℚ, p < q → (p ∈ zSet a ↔ p ∈ zSet a') :=
    fun p hp => le_mm_iff.mp h2 p (by rw [hq]; exact WithTop.coe_lt_coe.mpr hp)
  have agree_b' : ∀ p : ℚ, p < q → (p ∈ zSet b ↔ p ∈ zSet b') := fun p hp =>
    ((pos_below hq p hp).symm.trans (agree_a' p hp)).trans (pos_below hq' p hp)
  have agree_ba' : ∀ p : ℚ, p < q → (p ∈ zSet b ↔ p ∈ zSet a') := fun p hp =>
    (pos_below hq p hp).symm.trans (agree_a' p hp)
  have agree_ab' : ∀ p : ℚ, p < q → (p ∈ zSet a ↔ p ∈ zSet b') := fun p hp =>
    (pos_below hq p hp).trans (agree_b' p hp)
  have m1 := pos_mem hq
  have m2 := pos_mem hq'
  by_cases hc : (q ∈ zSet a ↔ q ∈ zSet a')
  · left
    constructor
    · rw [mem_cone_iff hq]; intro p hp
      rcases hp.lt_or_eq with hp | rfl
      · exact agree_a' p hp
      · exact hc
    · rw [mem_cone_iff hba]; intro p hp
      rcases hp.lt_or_eq with hp | rfl
      · exact agree_b' p hp
      · tauto
  · right
    constructor
    · rw [mem_cone_iff hba]; intro p hp
      rcases hp.lt_or_eq with hp | rfl
      · exact agree_ba' p hp
      · tauto
    · rw [mem_cone_iff hq]; intro p hp
      rcases hp.lt_or_eq with hp | rfl
      · exact agree_ab' p hp
      · tauto

lemma vertex_of_cones {a b a' b' : Z} (hab : a ≠ b)
    (h : a' ∈ cone a b ∧ b' ∈ cone b a) :
    leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') := by
  rw [leafJoin_eq_iff]
  refine ⟨(mm_of_cones h.1 h.2 hab).symm, le_of_lt h.1⟩

lemma vertex_iff_cones {a b a' b' : Z} (hab : a ≠ b) (hab' : a' ≠ b') :
    leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') ↔
      (a' ∈ cone a b ∧ b' ∈ cone b a) ∨ (a' ∈ cone b a ∧ b' ∈ cone a b) := by
  refine ⟨mem_cone_of_vertex hab hab', ?_⟩
  rintro (h | h)
  · exact vertex_of_cones hab h
  · rw [leafJoin_comm a b]; exact vertex_of_cones (Ne.symm hab) h

lemma cone_eq_of_mem {a b a' : Z} (hab : a ≠ b) (ha' : a' ∈ cone a b) (b' : Z)
    (hb' : b' ∈ cone b a) : cone a' b' = cone a b := by
  obtain ⟨q, hq⟩ := exists_pos hab
  have hq' : mm a' b' = q := by rw [mm_of_cones ha' hb' hab, hq]
  ext z
  rw [mem_cone_iff hq, mem_cone_iff hq']
  have ha'' := (mem_cone_iff hq).mp ha'
  constructor
  · intro hz p hp; exact (ha'' p hp).trans (hz p hp)
  · intro hz p hp; exact (ha'' p hp).symm.trans (hz p hp)

/-- Under a vertex equality, the cones of the new pair are the old cones (possibly swapped). -/
lemma cones_of_vertex {a b a' b' : Z} (hab : a ≠ b) (hab' : a' ≠ b')
    (hv : leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b')) :
    (a' ∈ cone a b ∧ cone a' b' = cone a b ∧ cone b' a' = cone b a) ∨
      (a' ∉ cone a b ∧ cone a' b' = cone b a ∧ cone b' a' = cone a b) := by
  rcases mem_cone_of_vertex hab hab' hv with h | h
  · left
    exact ⟨h.1, cone_eq_of_mem hab h.1 b' h.2, cone_eq_of_mem (Ne.symm hab) h.2 a' h.1⟩
  · right
    exact ⟨fun h' => cone_disj hab h' h.1, cone_eq_of_mem (Ne.symm hab) h.1 b' h.2,
      cone_eq_of_mem hab h.2 a' h.1⟩

/-- `a` contains the position of first difference with `b`. -/
def bitP (a b : Z) : Prop := ∃ q : ℚ, mm a b = q ∧ q ∈ zSet a

lemma bitP_iff {a b : Z} {q : ℚ} (h : mm a b = q) : bitP a b ↔ q ∈ zSet a := by
  constructor
  · rintro ⟨q', h', hm⟩
    rw [h] at h'; cases WithTop.coe_injective h'; exact hm
  · intro hm; exact ⟨q, h, hm⟩

lemma bitP_of_vertex {a b a' b' : Z} (hab : a ≠ b) (hab' : a' ≠ b')
    (hv : leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b')) :
    (bitP a' b' ↔ (bitP a b ↔ a' ∈ cone a b)) := by
  obtain ⟨q, hq⟩ := exists_pos hab
  have hq' : mm a' b' = q := (leafJoin_eq_iff.mp hv).1 ▸ hq
  rw [bitP_iff hq, bitP_iff hq', mem_cone_iff hq]
  have h2 := (leafJoin_eq_iff.mp hv).2
  have agree : ∀ p : ℚ, p < q → (p ∈ zSet a ↔ p ∈ zSet a') :=
    fun p hp => le_mm_iff.mp h2 p (by rw [hq]; exact WithTop.coe_lt_coe.mpr hp)
  constructor
  · intro hm
    constructor
    · intro ha p hp
      rcases hp.lt_or_eq with hp | rfl
      · exact agree p hp
      · tauto
    · intro hc; exact (hc q le_rfl).mpr hm
  · intro hiff
    by_cases ha : q ∈ zSet a
    · exact ((hiff.mp ha) q le_rfl).mp ha
    · by_contra hna
      apply ha
      apply hiff.mpr
      intro p hp
      rcases hp.lt_or_eq with hp | rfl
      · exact agree p hp
      · tauto

/-! ### Block property of convex orders -/

lemma fraisse_of_cones {a b x y z : Z} (hab : a ≠ b) (hx : x ∈ cone a b) (hy : y ∈ cone a b)
    (hz : z ∈ cone b a) (hxy : x ≠ y) : fraisseRel z x y = true := by
  rw [fraisse_iff]
  refine ⟨(ne_of_cones hab hx hz).symm, (ne_of_cones hab hy hz).symm, hxy, ?_⟩
  rw [mm_comm z x, mm_of_cones hx hz hab]
  exact lt_mm_of_cone hx hy

lemma block_step {O : Z → Z → Prop} (hconv : IsConvexOrder fraisseRel O)
    (htot : ∀ x y, x ≠ y → O x y ∨ O y x) (hasym : ∀ x y, O x y → ¬ O y x)
    {a b x y z : Z} (hab : a ≠ b) (hx : x ∈ cone a b) (hy : y ∈ cone a b) (hz : z ∈ cone b a) :
    (O x z → O y z) ∧ (O z x → O z y) := by
  by_cases hxy : x = y
  · subst hxy; exact ⟨id, id⟩
  have hF := fraisse_of_cones hab hx hy hz hxy
  have hzy : z ≠ y := (ne_of_cones hab hy hz).symm
  have hzx : z ≠ x := (ne_of_cones hab hx hz).symm
  constructor
  · intro h1
    rcases htot y z (Ne.symm hzy) with h2 | h2
    · exact h2
    · exfalso
      have := hconv x y hxy x (Or.inl rfl) y (Or.inr (Or.inl rfl)) z h1 h2
      rcases this with h | h | h
      · exact hzx h
      · exact hzy h
      · rw [hF] at h; exact Bool.noConfusion h
  · intro h1
    rcases htot z y hzy with h2 | h2
    · exact h2
    · exfalso
      have := hconv y x (Ne.symm hxy) y (Or.inl rfl) x (Or.inr (Or.inl rfl)) z h2 h1
      rcases this with h | h | h
      · exact hzy h
      · exact hzx h
      · have hF' := fraisse_of_cones hab hy hx hz (Ne.symm hxy)
        rw [hF'] at h; exact Bool.noConfusion h

lemma block {O : Z → Z → Prop} (hconv : IsConvexOrder fraisseRel O)
    (htot : ∀ x y, x ≠ y → O x y ∨ O y x) (hasym : ∀ x y, O x y → ¬ O y x)
    {a b a1 a2 b1 b2 : Z} (hab : a ≠ b) (ha1 : a1 ∈ cone a b) (ha2 : a2 ∈ cone a b)
    (hb1 : b1 ∈ cone b a) (hb2 : b2 ∈ cone b a) : (O a1 b1 ↔ O a2 b2) := by
  have s1 := block_step hconv htot hasym hab ha1 ha2 hb1
  have s1' := block_step hconv htot hasym hab ha2 ha1 hb1
  have s2 := block_step hconv htot hasym (Ne.symm hab) hb1 hb2 ha2
  have s2' := block_step hconv htot hasym (Ne.symm hab) hb2 hb1 ha2
  constructor
  · intro h; exact s2.2 (s1.1 h)
  · intro h; exact s1'.1 (s2'.2 h)

/-! ### Automorphisms -/

lemma aut_ne {g : Equiv.Perm Z} {a b : Z} (h : a ≠ b) : g a ≠ g b := fun h' => h (g.injective h')

lemma aut_cone {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b z : Z} (h : a ≠ b) :
    g z ∈ cone (g a) (g b) ↔ z ∈ cone a b := by
  rw [mem_cone_iff_fraisse h, mem_cone_iff_fraisse (aut_ne h)]
  have : fraisseRel (g b) (g a) (g z) = fraisseRel b a z := hg b a z
  rw [this, g.injective.eq_iff]

lemma aut_vertex {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b a' b' : Z} (hab : a ≠ b) (hab' : a' ≠ b')
    (hv : leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b')) :
    leafJoin (zSet (g a)) (zSet (g b)) = leafJoin (zSet (g a')) (zSet (g b')) := by
  rw [vertex_iff_cones hab hab'] at hv
  rw [vertex_iff_cones (aut_ne hab) (aut_ne hab'), aut_cone hg hab, aut_cone hg hab,
    aut_cone hg (Ne.symm hab), aut_cone hg (Ne.symm hab)]
  exact hv

lemma aut_bit {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b a' b' : Z} (hab : a ≠ b) (hab' : a' ≠ b')
    (hv : leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b')) :
    ((bitP (g a') (g b') ↔ bitP (g a) (g b)) ↔ (bitP a' b' ↔ bitP a b)) := by
  have h1 := bitP_of_vertex hab hab' hv
  have h2 := bitP_of_vertex (aut_ne (g := g) hab) (aut_ne hab') (aut_vertex hg hab hab' hv)
  rw [aut_cone hg hab] at h2
  rw [h1, h2]; tauto

/-! ### The induced bijection on vertices -/

/-- `w` is a branchpoint. -/
def IsBr (w : Vtx) : Prop := ∃ p : Z × Z, p.1 ≠ p.2 ∧ leafJoin (zSet p.1) (zSet p.2) = w

open Classical in
/-- The action of a permutation on vertices (identity off branchpoints). -/
noncomputable def gV (g : Equiv.Perm Z) (w : Vtx) : Vtx :=
  if h : IsBr w then leafJoin (zSet (g h.choose.1)) (zSet (g h.choose.2)) else w

lemma gV_spec {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b : Z} (h : a ≠ b) :
    gV g (leafJoin (zSet a) (zSet b)) = leafJoin (zSet (g a)) (zSet (g b)) := by
  have hb : IsBr (leafJoin (zSet a) (zSet b)) := ⟨(a, b), h, rfl⟩
  unfold gV
  rw [dif_pos hb]
  exact aut_vertex hg hb.choose_spec.1 h hb.choose_spec.2

lemma gV_br {g : Equiv.Perm Z} (hg : g ∈ AutF) {w : Vtx} (hw : IsBr w) : IsBr (gV g w) := by
  obtain ⟨p, hp, rfl⟩ := hw
  rw [gV_spec hg hp]; exact ⟨(g p.1, g p.2), aut_ne hp, rfl⟩

lemma gV_inv {g : Equiv.Perm Z} (hg : g ∈ AutF) (w : Vtx) : gV g⁻¹ (gV g w) = w := by
  by_cases hw : IsBr w
  · obtain ⟨p, hp, rfl⟩ := hw
    rw [gV_spec hg hp, gV_spec (inv_mem hg) (aut_ne hp)]
    simp
  · have : gV g w = w := by unfold gV; rw [dif_neg hw]
    rw [this]; unfold gV; rw [dif_neg hw]

/-- The vertex bijection induced by an automorphism. -/
noncomputable def gVe {g : Equiv.Perm Z} (hg : g ∈ AutF) : Vtx ≃ Vtx where
  toFun := gV g
  invFun := gV g⁻¹
  left_inv := gV_inv hg
  right_inv := fun w => by
    have := gV_inv (inv_mem hg) w
    rwa [inv_inv] at this

open Classical in
/-- The cone-name flip induced by an automorphism at a vertex. -/
noncomputable def gφ (g : Equiv.Perm Z) (w : Vtx) : Bool :=
  if h : IsBr w then
    xor (decide (bitP (g h.choose.1) (g h.choose.2))) (decide (bitP h.choose.1 h.choose.2))
  else false

open Classical in
lemma gφ_spec {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b : Z} (h : a ≠ b) :
    gφ g (leafJoin (zSet a) (zSet b)) =
      xor (decide (bitP (g a) (g b))) (decide (bitP a b)) := by
  have hb : IsBr (leafJoin (zSet a) (zSet b)) := ⟨(a, b), h, rfl⟩
  unfold gφ
  rw [dif_pos hb]
  have hv := hb.choose_spec.2
  have key := aut_bit hg hb.choose_spec.1 h hv
  -- key : (bitP (g a) (g b) ↔ bitP (g c1) (g c2)) ↔ (bitP a b ↔ bitP c1 c2)
  generalize hb.choose = c at key ⊢
  by_cases h1 : bitP (g a) (g b) <;> by_cases h2 : bitP a b <;>
    by_cases h3 : bitP (g c.1) (g c.2) <;> by_cases h4 : bitP c.1 c.2 <;> simp_all

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace PhyloCSP.RIAux

/-! ### Dyadic intervals and a measurable injective code for atoms -/

/-- The dyadic interval of level `L` with index `k`. -/
def dIk (L : ℕ) (k : ℤ) : Set ℝ := Set.Ico ((k : ℝ) / 2 ^ L) (((k : ℝ) + 1) / 2 ^ L)

/-- The dyadic interval of level `L` containing `t`. -/
def dI (L : ℕ) (t : ℝ) : Set ℝ := dIk L ⌊(2 : ℝ) ^ L * t⌋

lemma mem_dI (L : ℕ) (t : ℝ) : t ∈ dI L t := by
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  unfold dI dIk
  constructor
  · rw [div_le_iff₀ hp, mul_comm]; exact Int.floor_le _
  · rw [lt_div_iff₀ hp, mul_comm]; exact Int.lt_floor_add_one _

lemma dI_succ_sub (L : ℕ) (t : ℝ) : dI (L + 1) t ⊆ dI L t := by
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have hp' : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  unfold dI dIk
  apply Set.Ico_subset_Ico
  · rw [div_le_div_iff₀ hp hp', pow_succ]
    have h1 : (2 * (⌊(2:ℝ) ^ L * t⌋ : ℝ)) ≤ ⌊(2:ℝ) ^ L * 2 * t⌋ := by
      have : ((2 * ⌊(2:ℝ) ^ L * t⌋ : ℤ) : ℝ) ≤ (2:ℝ) ^ L * 2 * t := by
        push_cast
        have := Int.floor_le ((2:ℝ) ^ L * t)
        nlinarith
      have h := Int.le_floor.mpr this
      exact_mod_cast h
    nlinarith
  · rw [div_le_div_iff₀ hp' hp, pow_succ]
    have h1 : (⌊(2:ℝ) ^ L * 2 * t⌋ : ℝ) ≤ 2 * (⌊(2:ℝ) ^ L * t⌋ : ℝ) + 1 := by
      have : ⌊(2:ℝ) ^ L * 2 * t⌋ < 2 * ⌊(2:ℝ) ^ L * t⌋ + 2 := by
        rw [Int.floor_lt]
        push_cast
        have := Int.lt_floor_add_one ((2:ℝ) ^ L * t)
        nlinarith
      have : ⌊(2:ℝ) ^ L * 2 * t⌋ ≤ 2 * ⌊(2:ℝ) ^ L * t⌋ + 1 := by omega
      exact_mod_cast this
    nlinarith

lemma dI_anti (t : ℝ) : Antitone (fun L => dI L t) :=
  antitone_nat_of_succ_le (fun L => dI_succ_sub L t)

lemma dI_diam {L : ℕ} {t s : ℝ} (hs : s ∈ dI L t) : |s - t| < 1 / 2 ^ L := by
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have ht := mem_dI L t
  unfold dI dIk at hs ht
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := ht
  rw [abs_lt]
  constructor
  · have : (((⌊(2:ℝ) ^ L * t⌋ : ℝ) + 1) / 2 ^ L) - (⌊(2:ℝ) ^ L * t⌋ : ℝ) / 2 ^ L = 1 / 2 ^ L := by
      field_simp; ring
    linarith
  · have : (((⌊(2:ℝ) ^ L * t⌋ : ℝ) + 1) / 2 ^ L) - (⌊(2:ℝ) ^ L * t⌋ : ℝ) / 2 ^ L = 1 / 2 ^ L := by
      field_simp; ring
    linarith

lemma iInter_dI (t : ℝ) : (⋂ L, dI L t) = {t} := by
  ext s
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
    have := dI_diam (h L)
    rw [one_div_pow] at hL
    linarith
  · rintro rfl L; exact mem_dI L s

lemma measurableSet_dI (L : ℕ) (t : ℝ) : MeasurableSet (dI L t) := by
  unfold dI dIk; exact measurableSet_Ico

lemma measurable_dmass (L : ℕ) : Measurable (fun p : Measure ℝ × ℝ => p.1 (dI L p.2)) := by
  have h1 : Measurable (fun p : Measure ℝ × ℤ => p.1 (dIk L p.2)) := by
    apply measurable_from_prod_countable_left
    intro k
    exact Measure.measurable_coe (by unfold dIk; exact measurableSet_Ico : MeasurableSet (dIk L k))
  have h2 : Measurable (fun p : Measure ℝ × ℝ => (p.1, ⌊(2:ℝ) ^ L * p.2⌋)) :=
    measurable_fst.prodMk ((Int.measurable_floor (R := ℝ)).comp (measurable_const.mul measurable_snd))
  exact h1.comp h2

/-- The atom mass, computed by dyadic intervals. -/
noncomputable def amass (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ := ⨅ L : ℕ, μ (dI L t)

lemma measurable_amass : Measurable (fun p : Measure ℝ × ℝ => amass p.1 p.2) :=
  Measurable.iInf (fun L => measurable_dmass L)

lemma amass_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : amass μ t = μ {t} := by
  unfold amass
  rw [← iInter_dI t, Antitone.measure_iInter (dI_anti t)
    (fun L => (measurableSet_dI L t).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]

/-- The admissibility predicate used to choose the level of an atom. -/
def LP (p : Measure ℝ × ℝ) (L : ℕ) : Prop :=
  p.1 (dI L p.2) < 2 * amass p.1 p.2 ∨ ¬ ∃ L' : ℕ, p.1 (dI L' p.2) < 2 * amass p.1 p.2

lemma LP_ex (p : Measure ℝ × ℝ) : ∃ L, LP p L := by
  by_cases h : ∃ L' : ℕ, p.1 (dI L' p.2) < 2 * amass p.1 p.2
  · obtain ⟨L, hL⟩ := h; exact ⟨L, Or.inl hL⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The level of an atom. -/
noncomputable def LL (p : Measure ℝ × ℝ) : ℕ := Nat.find (LP_ex p)

lemma measurable_LL : Measurable LL := by
  classical
  apply measurable_find
  intro k
  have hA : ∀ L', MeasurableSet {p : Measure ℝ × ℝ | p.1 (dI L' p.2) < 2 * amass p.1 p.2} :=
    fun L' => measurableSet_lt (measurable_dmass L') (measurable_const.mul measurable_amass)
  have hB : MeasurableSet {p : Measure ℝ × ℝ | ∃ L', p.1 (dI L' p.2) < 2 * amass p.1 p.2} := by
    rw [Set.ofPred_exists]; exact MeasurableSet.iUnion hA
  exact (hA k).union hB.compl

open Classical in
/-- The atom code: `0` off atoms, and an injective code on atoms. -/
noncomputable def code (μ : Measure ℝ) (t : ℝ) : ℕ :=
  if amass μ t = 0 then 0 else
    1 + Nat.pair (LL (μ, t)) (Encodable.encode (⌊(2:ℝ) ^ LL (μ, t) * t⌋))

lemma measurable_code : Measurable (fun p : Measure ℝ × ℝ => code p.1 p.2) := by
  classical
  have hz : MeasurableSet {p : Measure ℝ × ℝ | amass p.1 p.2 = 0} :=
    measurable_amass (measurableSet_singleton 0)
  have hg : Measurable (fun q : ℕ × ℝ => 1 + Nat.pair q.1 (Encodable.encode (⌊(2:ℝ) ^ q.1 * q.2⌋))) := by
    apply measurable_from_prod_countable_right
    intro n
    have : Measurable (fun t : ℝ => ⌊(2:ℝ) ^ n * t⌋) :=
      (Int.measurable_floor (R := ℝ)).comp (measurable_const.mul measurable_id)
    exact (measurable_from_top (f := fun k : ℤ => 1 + Nat.pair n (Encodable.encode k))).comp this
  have hm : Measurable (fun p : Measure ℝ × ℝ =>
      1 + Nat.pair (LL p) (Encodable.encode (⌊(2:ℝ) ^ LL p * p.2⌋))) :=
    hg.comp (measurable_LL.prodMk measurable_snd)
  have : (fun p : Measure ℝ × ℝ => code p.1 p.2) =
      fun p => if amass p.1 p.2 = 0 then 0 else
        1 + Nat.pair (LL p) (Encodable.encode (⌊(2:ℝ) ^ LL p * p.2⌋)) := by
    funext p; rfl
  rw [this]
  exact Measurable.ite hz measurable_const hm

lemma code_eq_zero_iff (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : code μ t = 0 ↔ μ {t} = 0 := by
  unfold code
  rw [amass_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma LP_atom (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : μ {t} ≠ 0) :
    μ (dI (LL (μ, t)) t) < 2 * μ {t} := by
  have hex : ∃ L' : ℕ, μ (dI L' t) < 2 * amass μ t := by
    rw [amass_eq]
    have hlt : μ {t} < 2 * μ {t} := by
      have hfin : μ {t} ≠ ∞ := measure_ne_top _ _
      rw [two_mul]; exact ENNReal.lt_add_right hfin ht
    have : (⨅ L, μ (dI L t)) < 2 * μ {t} := by
      have := amass_eq μ t
      unfold amass at this; rw [this]; exact hlt
    exact iInf_lt_iff.mp this
  classical
  have hspec := Nat.find_spec (LP_ex (μ, t))
  have : LL (μ, t) = Nat.find (LP_ex (μ, t)) := rfl
  rw [this]
  rcases hspec with h | h
  · simpa [amass_eq] using h
  · exact absurd hex h

lemma code_inj (μ : Measure ℝ) [IsFiniteMeasure μ] {s t : ℝ} (hs : μ {s} ≠ 0) (ht : μ {t} ≠ 0)
    (h : code μ s = code μ t) : s = t := by
  have hs' : amass μ s ≠ 0 := by rwa [amass_eq]
  have ht' : amass μ t ≠ 0 := by rwa [amass_eq]
  unfold code at h
  rw [if_neg hs', if_neg ht'] at h
  have h2 := Nat.add_left_cancel h
  have h3 := Nat.pair_eq_pair.mp h2
  obtain ⟨hL, hk⟩ := h3
  have hk' := Encodable.encode_injective hk
  set L := LL (μ, s) with hLdef
  have hI : dI L s = dI L t := by
    unfold dI; rw [hk', hL]
  have h1 := LP_atom μ hs
  have h2' := LP_atom μ ht
  rw [← hLdef] at h1
  rw [← hL] at h2'
  by_contra hne
  have hsub : ({s, t} : Set ℝ) ⊆ dI L s := by
    intro x hx
    rcases hx with rfl | rfl
    · exact mem_dI L x
    · rw [hI]; exact mem_dI L x
  have hpair : μ {s, t} = μ {s} + μ {t} := by
    rw [Set.insert_eq, measure_union (by simpa using hne) (measurableSet_singleton t)]
  have hge : μ {s} + μ {t} ≤ μ (dI L s) := hpair ▸ measure_mono hsub
  rw [hI] at h1
  rcases le_total (μ {s}) (μ {t}) with hle | hle
  · have : 2 * μ {s} ≤ μ (dI L t) := by
      rw [two_mul]; rw [← hI]; exact le_trans (add_le_add le_rfl hle) hge
    rw [← hI] at this h1
    exact absurd h1 (not_lt.mpr this)
  · have : 2 * μ {t} ≤ μ (dI L t) := by
      rw [two_mul]; rw [← hI]; exact le_trans (add_le_add hle le_rfl) hge
    exact absurd h2' (not_lt.mpr this)

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhyloCSP.RIAux

/-- If, conditionally on a random probability measure `Λ`, two real variables are iid with law `Λ`
(in joint-law form), then they almost surely do not coincide at a non-atom of `Λ`. -/
lemma tie_null {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Λ : Ω → Measure ℝ) (R1 R2 : Ω → ℝ) (hΛ : Measurable Λ) (h1 : Measurable R1)
    (h2 : Measurable R2) (hprob : ∀ ω, IsProbabilityMeasure (Λ ω))
    (hjoint : ∀ (A0 A1 : Set ℝ), MeasurableSet A0 → MeasurableSet A1 →
      ∀ B : Set (Measure ℝ), MeasurableSet B →
        P {ω | Λ ω ∈ B ∧ R1 ω ∈ A0 ∧ R2 ω ∈ A1} = ∫⁻ ω in {ω | Λ ω ∈ B}, Λ ω A0 * Λ ω A1 ∂P) :
    P {ω | R1 ω = R2 ω ∧ amass (Λ ω) (R1 ω) = 0} = 0 := by
  let κΛ : Kernel Ω ℝ := ⟨Λ, hΛ⟩
  haveI : IsMarkovKernel κΛ := ⟨fun ω => hprob ω⟩
  let κ : Kernel Ω (Measure ℝ × (ℝ × ℝ)) := Kernel.deterministic Λ hΛ ×ₖ (κΛ ×ₖ κΛ)
  have hκ : ∀ ω, κ ω = (Measure.dirac (Λ ω)).prod ((Λ ω).prod (Λ ω)) := by
    intro ω
    simp only [κ, Kernel.prod_apply, Kernel.deterministic_apply]
    rfl
  let Φ : Ω → Measure ℝ × (ℝ × ℝ) := fun ω => (Λ ω, R1 ω, R2 ω)
  have hΦ : Measurable Φ := hΛ.prodMk (h1.prodMk h2)
  let μ1 := P.map Φ
  let μ2 := P.bind κ
  haveI : IsProbabilityMeasure μ1 := Measure.isProbabilityMeasure_map hΦ.aemeasurable
  have hμ2univ : μ2 Set.univ = 1 := by
    simp only [μ2]
    rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]
    simp [measure_univ]
  have heq : μ1 = μ2 := by
    let C : Set (Set (Measure ℝ × (ℝ × ℝ))) :=
      Set.image2 (· ×ˢ ·) {s : Set (Measure ℝ) | MeasurableSet s}
        (Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {s : Set ℝ | MeasurableSet s})
    refine MeasureTheory.ext_of_generate_finite C ?_ ?_ ?_ ?_
    · symm
      apply generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
        generateFrom_prod isCountablySpanning_measurableSet
        (isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet)
    · exact IsPiSystem.prod MeasurableSpace.isPiSystem_measurableSet (IsPiSystem.prod MeasurableSpace.isPiSystem_measurableSet MeasurableSpace.isPiSystem_measurableSet)
    · rintro _ ⟨W, hW, _, ⟨A0, hA0, A1, hA1, rfl⟩, rfl⟩
      replace hW : MeasurableSet W := hW
      replace hA0 : MeasurableSet A0 := hA0
      replace hA1 : MeasurableSet A1 := hA1
      have hmeas : MeasurableSet (W ×ˢ (A0 ×ˢ A1)) := hW.prod (hA0.prod hA1)
      simp only [μ1, μ2]
      rw [Measure.map_apply hΦ hmeas, Measure.bind_apply hmeas κ.measurable.aemeasurable]
      have : Φ ⁻¹' (W ×ˢ (A0 ×ˢ A1)) = {ω | Λ ω ∈ W ∧ R1 ω ∈ A0 ∧ R2 ω ∈ A1} := by
        ext ω; simp [Φ]
      rw [this, hjoint A0 A1 hA0 hA1 W hW]
      have hset : MeasurableSet {ω | Λ ω ∈ W} := hΛ hW
      rw [← lintegral_indicator hset]
      apply lintegral_congr
      intro ω
      rw [hκ ω, Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _ hW]
      by_cases hw : Λ ω ∈ W
      · simp [Set.indicator_of_mem (show ω ∈ {ω | Λ ω ∈ W} from hw), Set.indicator_of_mem hw]
      · simp [Set.indicator_of_notMem (show ω ∉ {ω | Λ ω ∈ W} from hw), Set.indicator_of_notMem hw]
    · rw [hμ2univ, measure_univ]
  let G : Set (Measure ℝ × (ℝ × ℝ)) := {p | p.2.1 = p.2.2 ∧ amass p.1 p.2.1 = 0}
  have hG : MeasurableSet G := by
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)
    · have : Measurable (fun p : Measure ℝ × (ℝ × ℝ) => amass p.1 p.2.1) :=
        measurable_amass.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      exact this (measurableSet_singleton 0)
  have hpre : {ω | R1 ω = R2 ω ∧ amass (Λ ω) (R1 ω) = 0} = Φ ⁻¹' G := rfl
  rw [hpre, ← Measure.map_apply hΦ hG]
  change μ1 G = 0
  rw [heq]
  simp only [μ2]
  rw [Measure.bind_apply hG κ.measurable.aemeasurable]
  have hz : ∀ ω, κ ω G = 0 := by
    intro ω
    rw [hκ ω, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hG]
    have hS : MeasurableSet (Prod.mk (Λ ω) ⁻¹' G) := measurable_prodMk_left hG
    rw [Measure.prod_apply hS]
    have : ∀ x : ℝ, (Λ ω) (Prod.mk x ⁻¹' (Prod.mk (Λ ω) ⁻¹' G)) = 0 := by
      intro x
      by_cases hx : amass (Λ ω) x = 0
      · apply measure_mono_null (t := {x})
        · intro y hy
          simp only [Set.mem_preimage, G, Set.mem_setOf_eq] at hy
          exact hy.1.symm
        · rw [← amass_eq]; exact hx
      · have : Prod.mk x ⁻¹' (Prod.mk (Λ ω) ⁻¹' G) = ∅ := by
          ext y
          simp only [Set.mem_preimage, G, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hx h.2
        rw [this, measure_empty]
    simp [this]
  simp [hz]

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.RIAux

/-- Coin indices: (vertex, order index, atom code). -/
abbrev CI : Type := Vtx × ℕ × ℕ

/-- Coin configurations. -/
abbrev CS : Type := CI → Bool

/-- The fair coin. -/
noncomputable def fc : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure fc := by unfold fc; infer_instance

/-- Independent fair coins. -/
noncomputable def coin : Measure CS := Measure.infinitePi (fun _ : CI => fc)

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma fc_singleton (b : Bool) : fc {b} = 2⁻¹ := by
  unfold fc
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

lemma measurable_bool_fun (f : Bool → Bool) : Measurable f := measurable_from_top

lemma fc_map_xor (c : Bool) : fc.map (fun b => xor b c) = fc := by
  rw [Measure.ext_iff_singleton]
  intro a
  rw [Measure.map_apply (measurable_bool_fun _) (measurableSet_singleton a)]
  have : (fun b => xor b c) ⁻¹' {a} = {xor a c} := by
    ext b; cases b <;> cases c <;> cases a <;> simp
  rw [this, fc_singleton, fc_singleton]

/-- The coin transformation induced by an automorphism. -/
noncomputable def tau (g : Equiv.Perm Z) (c : CS) : CS :=
  fun i => xor (c (gV g i.1, i.2)) (gφ g i.1)

lemma measurable_tau (g : Equiv.Perm Z) : Measurable (tau g) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_bool_fun (fun x => xor x (gφ g i.1))).comp (measurable_pi_apply _)

lemma coin_map_tau {g : Equiv.Perm Z} (hg : g ∈ AutF) : coin.map (tau g) = coin := by
  let σ : CI ≃ CI := (gVe hg).prodCongr (Equiv.refl _)
  let f1 : CS → CS := fun c i => c (σ i)
  let f2 : CS → CS := fun c i => xor (c i) (gφ g i.1)
  have hf1 : Measurable f1 := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hf2 : Measurable f2 := measurable_pi_lambda _ fun i =>
    (measurable_bool_fun (fun x => xor x (gφ g i.1))).comp (measurable_pi_apply _)
  have htau : tau g = f2 ∘ f1 := by
    funext c i
    rfl
  rw [htau, ← Measure.map_map hf2 hf1]
  have h1 : coin.map f1 = coin := by
    have := Measure.infinitePi_map_piCongrLeft (fun _ : CI => fc) σ.symm
    have he : (MeasurableEquiv.piCongrLeft (fun _ : CI => Bool) σ.symm : CS → CS) = f1 := by
      funext c i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, f1]
    unfold coin
    rw [← he]
    exact this
  rw [h1]
  unfold coin
  have h2 := Measure.infinitePi_map_pi (fun _ : CI => fc) (f := fun i (x : Bool) => xor x (gφ g i.1))
    (fun i => measurable_bool_fun _)
  change Measure.map (fun x i => (fun i (x : Bool) => xor x (gφ g i.1)) i (x i))
    (Measure.infinitePi fun _ : CI => fc) = _
  rw [h2]
  congr 1
  funext i
  exact fc_map_xor _

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.RIAux

lemma measurable_decide' {α : Type} [MeasurableSpace α] (p : α → Prop) [DecidablePred p]
    (hp : Measurable p) : Measurable (fun x => decide (p x)) := by
  have hp' : MeasurableSet {x | p x} := measurableSet_setOf.mpr hp
  apply measurable_to_countable'
  intro b
  cases b
  · have : (fun x => decide (p x)) ⁻¹' {false} = {x | p x}ᶜ := by ext x; simp
    rw [this]; exact hp'.compl
  · have : (fun x => decide (p x)) ⁻¹' {true} = {x | p x} := by ext x; simp
    rw [this]; exact hp'

/-- Order families. -/
abbrev OF : Type := ℕ → Z → Z → Bool

section Con

variable (lam : ℕ → (Z → Z → Bool) → Measure ℝ) (r : ℕ → (Z → Z → Bool) → Z → ℝ)

/-- Atom code of the color of `x` in order `j`. -/
noncomputable def col (o : OF) (x : Z) (j : ℕ) : ℕ := code (lam j (o j)) (r j (o j) x)

/-- Combined colors. -/
noncomputable def Ucon (o : OF) : Z → ℕ → ℝ × ℕ := fun x j => (r j (o j) x, col lam r o x j)

/-- Both cones of `a ∨ b` contain a leaf of atom code `n` in order `j`. -/
def condP (o : OF) (a b : Z) (j n : ℕ) : Prop :=
  n ≠ 0 ∧ (∃ z, z ∈ cone a b ∧ col lam r o z j = n) ∧ (∃ z, z ∈ cone b a ∧ col lam r o z j = n)

/-- In order `j`, some leaf of code `n` in the cone of `a` precedes one in the cone of `b`. -/
def usedP (o : OF) (a b : Z) (j n : ℕ) : Prop :=
  ∃ z1 z2, z1 ∈ cone a b ∧ z2 ∈ cone b a ∧ col lam r o z1 j = n ∧ col lam r o z2 j = n ∧
    o j z1 z2 = true

open Classical in
/-- Pair states. -/
noncomputable def Rcon (o : OF) (c : CS) (a b : Z) (i : ℕ × ℕ) : Bool :=
  if a = b then false else
    if condP lam r o a b i.1 i.2 then decide (usedP lam r o a b i.1 i.2)
    else xor (c (leafJoin (zSet a) (zSet b), i.1, i.2)) (decide (bitP a b))

variable {lam r}

lemma measurable_col (hlam : ∀ j, Measurable (lam j)) (hr : ∀ j, Measurable (r j)) (x : Z)
    (j : ℕ) : Measurable (fun o : OF => col lam r o x j) :=
  measurable_code.comp (((hlam j).comp (measurable_pi_apply j)).prodMk
    ((measurable_pi_apply x).comp ((hr j).comp (measurable_pi_apply j))))

lemma measurable_Ucon (hlam : ∀ j, Measurable (lam j)) (hr : ∀ j, Measurable (r j)) :
    Measurable (Ucon lam r) :=
  measurable_pi_lambda _ fun x => measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply x).comp ((hr j).comp (measurable_pi_apply j))).prodMk
      (measurable_col hlam hr x j)

lemma measurable_eqn (hlam : ∀ j, Measurable (lam j)) (hr : ∀ j, Measurable (r j)) (z : Z)
    (j n : ℕ) : Measurable (fun o : OF => col lam r o z j = n) :=
  measurableSet_setOf.mp (measurableSet_eq_fun (measurable_col hlam hr z j) measurable_const)

lemma measurable_condP (hlam : ∀ j, Measurable (lam j)) (hr : ∀ j, Measurable (r j)) (a b : Z)
    (j n : ℕ) : Measurable (fun o : OF => condP lam r o a b j n) := by
  unfold condP
  refine Measurable.and measurable_const (Measurable.and ?_ ?_)
  · exact Measurable.exists fun z => measurable_const.and (measurable_eqn hlam hr z j n)
  · exact Measurable.exists fun z => measurable_const.and (measurable_eqn hlam hr z j n)

lemma measurable_usedP (hlam : ∀ j, Measurable (lam j)) (hr : ∀ j, Measurable (r j)) (a b : Z)
    (j n : ℕ) : Measurable (fun o : OF => usedP lam r o a b j n) := by
  unfold usedP
  refine Measurable.exists fun z1 => Measurable.exists fun z2 => ?_
  refine measurable_const.and (measurable_const.and ((measurable_eqn hlam hr z1 j n).and
    ((measurable_eqn hlam hr z2 j n).and ?_)))
  have : Measurable (fun o : OF => o j z1 z2) :=
    (measurable_pi_apply z2).comp ((measurable_pi_apply z1).comp (measurable_pi_apply j))
  exact measurableSet_setOf.mp (measurableSet_eq_fun this measurable_const)

lemma measurable_Rcon (hlam : ∀ j, Measurable (lam j)) (hr : ∀ j, Measurable (r j)) :
    Measurable (fun p : OF × CS => Rcon lam r p.1 p.2) := by
  classical
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b =>
    measurable_pi_lambda _ fun i => ?_
  by_cases hab : a = b
  · have : (fun p : OF × CS => Rcon lam r p.1 p.2 a b i) = fun _ => false := by
      funext p; simp [Rcon, hab]
    rw [this]; exact measurable_const
  · have : (fun p : OF × CS => Rcon lam r p.1 p.2 a b i) = fun p =>
        if condP lam r p.1 a b i.1 i.2 then decide (usedP lam r p.1 a b i.1 i.2)
        else xor (p.2 (leafJoin (zSet a) (zSet b), i.1, i.2)) (decide (bitP a b)) := by
      funext p; simp only [Rcon, hab, if_false]
    rw [this]
    refine Measurable.ite ?_ ?_ ?_
    · exact measurableSet_setOf.mpr ((measurable_condP hlam hr a b i.1 i.2).comp measurable_fst)
    · exact (measurable_decide' _ (measurable_usedP hlam hr a b i.1 i.2)).comp measurable_fst
    · exact (measurable_bool_fun (fun x => xor x (decide (bitP a b)))).comp
        ((measurable_pi_apply _).comp measurable_snd)

end Con

/-! ### Transport along an automorphism -/

lemma exists_cone_aut {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b : Z} (hab : a ≠ b) (Q : Z → Prop) :
    (∃ z, z ∈ cone a b ∧ Q (g z)) ↔ (∃ w, w ∈ cone (g a) (g b) ∧ Q w) := by
  constructor
  · rintro ⟨z, hz, hq⟩; exact ⟨g z, (aut_cone hg hab).mpr hz, hq⟩
  · rintro ⟨w, hw, hq⟩
    refine ⟨g.symm w, ?_, by simpa using hq⟩
    rw [← aut_cone hg hab]; simpa using hw

lemma exists2_cone_aut {g : Equiv.Perm Z} (hg : g ∈ AutF) {a b : Z} (hab : a ≠ b)
    (Q : Z → Z → Prop) :
    (∃ z1 z2, z1 ∈ cone a b ∧ z2 ∈ cone b a ∧ Q (g z1) (g z2)) ↔
      (∃ w1 w2, w1 ∈ cone (g a) (g b) ∧ w2 ∈ cone (g b) (g a) ∧ Q w1 w2) := by
  constructor
  · rintro ⟨z1, z2, h1, h2, hq⟩
    exact ⟨g z1, g z2, (aut_cone hg hab).mpr h1, (aut_cone hg (Ne.symm hab)).mpr h2, hq⟩
  · rintro ⟨w1, w2, h1, h2, hq⟩
    refine ⟨g.symm w1, g.symm w2, ?_, ?_, by simpa using hq⟩
    · rw [← aut_cone hg hab]; simpa using h1
    · rw [← aut_cone hg (Ne.symm hab)]; simpa using h2

/-- Re-indexing an order family by a permutation. -/
def Rg (g : Equiv.Perm Z) (o : OF) : OF := fun j a b => o j (g a) (g b)

lemma measurable_Rg (g : Equiv.Perm Z) : Measurable (Rg g) :=
  measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b =>
    (measurable_pi_apply (g b)).comp ((measurable_pi_apply (g a)).comp (measurable_pi_apply j))

section Transport

variable {lam : ℕ → (Z → Z → Bool) → Measure ℝ} {r : ℕ → (Z → Z → Bool) → Z → ℝ}

lemma Rcon_aut {g : Equiv.Perm Z} (hg : g ∈ AutF) (o : OF) (c : CS)
    (hlam : ∀ j, lam j (Rg g o j) = lam j (o j))
    (hrr : ∀ j x, r j (Rg g o j) x = r j (o j) (g x)) :
    (fun x => Ucon lam r o (g x)) = Ucon lam r (Rg g o) ∧
      (fun a b => Rcon lam r o c (g a) (g b)) = Rcon lam r (Rg g o) (tau g c) := by
  have hcol : ∀ z j, col lam r (Rg g o) z j = col lam r o (g z) j := by
    intro z j; unfold col; rw [hlam j, hrr j z]
  constructor
  · funext x j
    unfold Ucon
    rw [hrr j x, hcol x j]
  · funext a b i
    classical
    unfold Rcon
    by_cases hab : a = b
    · simp [hab]
    have hgab : g a ≠ g b := aut_ne hab
    rw [if_neg hgab, if_neg hab]
    have hcond : condP lam r (Rg g o) a b i.1 i.2 ↔ condP lam r o (g a) (g b) i.1 i.2 := by
      unfold condP
      simp only [hcol]
      rw [exists_cone_aut hg hab (fun w => col lam r o w i.1 = i.2),
        exists_cone_aut hg (Ne.symm hab) (fun w => col lam r o w i.1 = i.2)]
    have hused : usedP lam r (Rg g o) a b i.1 i.2 ↔ usedP lam r o (g a) (g b) i.1 i.2 := by
      unfold usedP
      simp only [hcol]
      exact exists2_cone_aut hg hab
        (fun w1 w2 => col lam r o w1 i.1 = i.2 ∧ col lam r o w2 i.1 = i.2 ∧ o i.1 w1 w2 = true)
    by_cases hc : condP lam r o (g a) (g b) i.1 i.2
    · rw [if_pos hc, if_pos (hcond.mpr hc)]
      simp only [hused]
    · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h))]
      unfold tau
      simp only
      rw [gV_spec hg hab, gφ_spec hg hab]
      generalize c (leafJoin (zSet (g a)) (zSet (g b)), i.1, i.2) = u
      generalize decide (bitP (g a) (g b)) = v
      generalize decide (bitP a b) = w
      cases u <;> cases v <;> cases w <;> rfl

end Transport

/-! ### Canonical pairs of branchpoints -/

/-- `p` represents `v` with the cone of `p.1` the one not containing the position. -/
def cpP (v : Vtx) (p : Z × Z) : Prop :=
  p.1 ≠ p.2 ∧ leafJoin (zSet p.1) (zSet p.2) = v ∧ ¬ bitP p.1 p.2

open Classical in
/-- Canonical pair of a vertex. -/
noncomputable def cp (v : Vtx) : Z × Z := if h : ∃ p, cpP v p then h.choose else (default, default)

lemma cp_spec {a b : Z} (h : a ≠ b) : cpP (leafJoin (zSet a) (zSet b)) (cp (leafJoin (zSet a) (zSet b))) := by
  have hex : ∃ p, cpP (leafJoin (zSet a) (zSet b)) p := by
    obtain ⟨q, hq⟩ := exists_pos h
    have hq' : mm b a = q := by rw [mm_comm]; exact hq
    by_cases hb : bitP a b
    · refine ⟨(b, a), Ne.symm h, (leafJoin_comm a b).symm, ?_⟩
      simp only
      rw [bitP_iff hq'] ; rw [bitP_iff hq] at hb
      exact (pos_mem hq).mp hb
    · exact ⟨(a, b), h, rfl, hb⟩
  unfold cp
  rw [dif_pos hex]
  exact hex.choose_spec

/-! ### Strict total orders -/

lemma sto_asymm {rel : Z → Z → Prop} (h : IsStrictTotalOrder Z rel) {x y : Z} (hxy : rel x y) :
    ¬ rel y x := by
  haveI := h; exact _root_.asymm hxy

lemma sto_tot {rel : Z → Z → Prop} (h : IsStrictTotalOrder Z rel) {x y : Z} (hxy : x ≠ y) :
    rel x y ∨ rel y x := by
  haveI := h
  rcases trichotomous_of rel x y with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 hxy
  · exact Or.inr h1

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.RIAux

/-- Within one atomic class, the order compares the two cones of a branchpoint uniformly. -/
lemma class_block (O : Z → Z → Bool) (hO : IsStrictTotalOrder Z (fun a b => O a b = true))
    (lm : Measure ℝ) [IsProbabilityMeasure lm] (rr : Z → ℝ) (ordt : ℝ → Z → Z → Bool)
    (hrule : ∀ x y : Z, x ≠ y →
      (rr x < rr y ∨ ∃ t : ℝ, lm {t} ≠ 0 ∧ rr x = t ∧ rr y = t ∧ ordt t x y = true) →
      O x y = true)
    (hconv : ∀ t : ℝ, lm {t} ≠ 0 →
      IsStrictTotalOrder Z (fun a b => ordt t a b = true) ∧
        IsConvexOrder fraisseRel (fun a b => ordt t a b = true))
    {n : ℕ} (hn : n ≠ 0) {a b z1 z1' z2 z2' : Z} (hab : a ≠ b) (h1 : z1 ∈ cone a b)
    (h1' : z1' ∈ cone a b) (h2 : z2 ∈ cone b a) (h2' : z2' ∈ cone b a)
    (c1 : code lm (rr z1) = n) (c1' : code lm (rr z1') = n) (c2 : code lm (rr z2) = n)
    (c2' : code lm (rr z2') = n) :
    (O z1 z2 = true ↔ O z1' z2' = true) := by
  have hmass : ∀ z, code lm (rr z) = n → lm {rr z} ≠ 0 := by
    intro z hz h
    have := (code_eq_zero_iff lm (rr z)).mpr h
    omega
  set t := rr z1 with htdef
  have ht : lm {t} ≠ 0 := hmass z1 c1
  have heq : ∀ z, code lm (rr z) = n → rr z = t := fun z hz =>
    code_inj lm (hmass z hz) ht (hz.trans c1.symm)
  have key : ∀ u w, u ≠ w → rr u = t → rr w = t → (O u w = true ↔ ordt t u w = true) := by
    intro u w huw hu hw
    constructor
    · intro hOuw
      rcases sto_tot (hconv t ht).1 huw with h | h
      · exact h
      · exfalso
        have := hrule w u (Ne.symm huw) (Or.inr ⟨t, ht, hw, hu, h⟩)
        exact sto_asymm hO hOuw this
    · intro h; exact hrule u w huw (Or.inr ⟨t, ht, hu, hw, h⟩)
  rw [key z1 z2 (ne_of_cones hab h1 h2) rfl (heq z2 c2),
    key z1' z2' (ne_of_cones hab h1' h2') (heq z1' c1') (heq z2' c2')]
  exact block (hconv t ht).2 (fun x y hxy => sto_tot (hconv t ht).1 hxy)
    (fun x y hxy => sto_asymm (hconv t ht).1 hxy) hab h1 h1' h2 h2'

section Pt

variable {lam : ℕ → (Z → Z → Bool) → Measure ℝ} {r : ℕ → (Z → Z → Bool) → Z → ℝ}

/-- The block property of order `j` of `o` on atomic classes. -/
def BlockJ (lam : ℕ → (Z → Z → Bool) → Measure ℝ) (r : ℕ → (Z → Z → Bool) → Z → ℝ)
    (o : OF) (j : ℕ) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ a b : Z, a ≠ b → ∀ z1 z1' z2 z2' : Z, z1 ∈ cone a b → z1' ∈ cone a b →
    z2 ∈ cone b a → z2' ∈ cone b a → col lam r o z1 j = n → col lam r o z1' j = n →
    col lam r o z2 j = n → col lam r o z2' j = n → (o j z1 z2 = true ↔ o j z1' z2' = true)

lemma usedP_iff {o : OF} {j n : ℕ} (hn : n ≠ 0) (hB : BlockJ lam r o j) {a b w1 w2 : Z}
    (hab : a ≠ b) (hw1 : w1 ∈ cone a b) (hw2 : w2 ∈ cone b a) (c1 : col lam r o w1 j = n)
    (c2 : col lam r o w2 j = n) : usedP lam r o a b j n ↔ o j w1 w2 = true := by
  constructor
  · rintro ⟨z1, z2, h1, h2, d1, d2, h⟩
    exact (hB n hn a b hab z1 w1 z2 w2 h1 hw1 h2 hw2 d1 c1 d2 c2).mp h
  · intro h; exact ⟨w1, w2, hw1, hw2, c1, c2, h⟩

lemma cond_iff_cone {a b a' : Z} (hab : a ≠ b) :
    (a = a' ∨ VtxLt (leafJoin (zSet a) (zSet a')) (leafJoin (zSet a) (zSet b))) ↔
      a' ∈ cone a b := by
  unfold VtxLt
  rw [leafJoin_eq, leafJoin_eq]
  simp only
  constructor
  · rintro (rfl | ⟨h1, _⟩)
    · exact self_mem_cone hab
    · exact h1
  · intro h
    by_cases ha : a = a'
    · exact Or.inl ha
    · right
      refine ⟨h, ?_⟩
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro q _
      exact ⟨fun h' => h'.2, fun h' => ⟨lt_trans h' h, h'⟩⟩

lemma Rcon_compat (o : OF) (c : CS) (hB : ∀ j, BlockJ lam r o j)
    (hord : ∀ j, IsStrictTotalOrder Z (fun a b => o j a b = true)) {a b a' b' : Z} (hab : a ≠ b)
    (hab' : a' ≠ b') (hv : leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b')) :
    Rcon lam r o c a' b' =
      if a = a' ∨ VtxLt (leafJoin (zSet a) (zSet a')) (leafJoin (zSet a) (zSet b))
      then Rcon lam r o c a b else fun i => !(Rcon lam r o c a b i) := by
  classical
  have hbit := bitP_of_vertex hab hab' hv
  rcases cones_of_vertex hab hab' hv with ⟨hin, e1, e2⟩ | ⟨hnot, e1, e2⟩
  · rw [if_pos ((cond_iff_cone hab).mpr hin)]
    funext i
    unfold Rcon
    rw [if_neg hab', if_neg hab]
    have hc : condP lam r o a' b' i.1 i.2 ↔ condP lam r o a b i.1 i.2 := by
      unfold condP; rw [e1, e2]
    have hu : usedP lam r o a' b' i.1 i.2 ↔ usedP lam r o a b i.1 i.2 := by
      unfold usedP; rw [e1, e2]
    have hb : bitP a' b' ↔ bitP a b := by rw [hbit]; tauto
    by_cases h : condP lam r o a b i.1 i.2
    · rw [if_pos (hc.mpr h), if_pos h]; exact decide_eq_decide.mpr hu
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, hv]
      rw [decide_eq_decide.mpr hb]
  · rw [if_neg (fun h => hnot ((cond_iff_cone hab).mp h))]
    funext i
    unfold Rcon
    rw [if_neg hab', if_neg hab]
    have hc : condP lam r o a' b' i.1 i.2 ↔ condP lam r o a b i.1 i.2 := by
      unfold condP; rw [e1, e2]; tauto
    have hb : bitP a' b' ↔ ¬ bitP a b := by rw [hbit]; tauto
    by_cases h : condP lam r o a b i.1 i.2
    · rw [if_pos (hc.mpr h), if_pos h]
      obtain ⟨hn, ⟨w1, hw1, c1⟩, ⟨w2, hw2, c2⟩⟩ := h
      have hu1 := usedP_iff hn (hB i.1) hab hw1 hw2 c1 c2
      have hu2 : usedP lam r o a' b' i.1 i.2 ↔ o i.1 w2 w1 = true := by
        unfold usedP; rw [e1, e2]
        exact usedP_iff (a := b) (b := a) hn (hB i.1) (Ne.symm hab) hw2 hw1 c2 c1
      have hne : w1 ≠ w2 := ne_of_cones hab hw1 hw2
      have hord' : (o i.1 w2 w1 = true ↔ ¬ o i.1 w1 w2 = true) :=
        ⟨fun h h' => sto_asymm (hord i.1) h' h, fun h => (sto_tot (hord i.1) hne).resolve_left h⟩
      have key : usedP lam r o a' b' i.1 i.2 ↔ ¬ usedP lam r o a b i.1 i.2 :=
        hu2.trans (hord'.trans (not_congr hu1.symm))
      by_cases hu : usedP lam r o a b i.1 i.2
      · simp [hu, key]
      · simp [hu, key]
    · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, hv]
      by_cases hbb : bitP a b
      · cases c (leafJoin (zSet a') (zSet b'), i.1, i.2) <;> simp [hbb, hb]
      · cases c (leafJoin (zSet a') (zSet b'), i.1, i.2) <;> simp [hbb, hb]

end Pt

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.RIAux

section Rule

variable {lam : ℕ → (Z → Z → Bool) → Measure ℝ} {r : ℕ → (Z → Z → Bool) → Z → ℝ}

lemma rule_pt (o : OF) (c : CS) (j : ℕ) (ordt : ℝ → Z → Z → Bool)
    (hO : IsStrictTotalOrder Z (fun a b => o j a b = true))
    [IsProbabilityMeasure (lam j (o j))]
    (hrule : ∀ x y : Z, x ≠ y →
      (r j (o j) x < r j (o j) y ∨ ∃ t : ℝ, lam j (o j) {t} ≠ 0 ∧ r j (o j) x = t ∧
        r j (o j) y = t ∧ ordt t x y = true) → o j x y = true)
    (hB : BlockJ lam r o j)
    (hties : ∀ x y : Z, x ≠ y →
      ¬ (r j (o j) x = r j (o j) y ∧ amass (lam j (o j)) (r j (o j) x) = 0)) :
    ∀ x y : Z, x ≠ y →
      (o j x y = true ↔
        ruleZ (Ucon lam r o) (fun v => Rcon lam r o c (cp v).1 (cp v).2) j x y) := by
  intro x y hxy
  classical
  set lm := lam j (o j) with hlm
  set rr := r j (o j) with hrr
  have hcolx : col lam r o x j = code lm (rr x) := rfl
  have hcoly : col lam r o y j = code lm (rr y) := rfl
  unfold ruleZ
  simp only [Ucon, Prod.Lex.lt_iff, ofLex_toLex]
  rcases lt_trichotomy (rr x) (rr y) with hlt | heq | hgt
  · constructor
    · intro _; exact Or.inl (Or.inl hlt)
    · intro _; exact hrule x y hxy (Or.inl hlt)
  · have heq' : r j (o j) x = r j (o j) y := heq
    have hcxy : col lam r o x j = col lam r o y j := by rw [hcolx, hcoly, heq]
    rw [← hcxy, ← heq']
    have hmass : lm {rr x} ≠ 0 := by
      intro h
      apply hties x y hxy
      exact ⟨heq, by rw [amass_eq]; exact h⟩
    set n := code lm (rr x) with hn
    have hn0 : n ≠ 0 := fun h => hmass ((code_eq_zero_iff lm (rr x)).mp h)
    have hcy : col lam r o y j = n := by rw [hcoly, ← heq]
    have hcx : col lam r o x j = n := hcolx
    have hne : (symmDiff (zSet x) (zSet y)).Nonempty := Finset.symmDiff_nonempty.mpr hxy
    simp only [lt_irrefl, false_or, true_and]
    -- canonical pair
    obtain ⟨hab, hv, hnb⟩ := cp_spec hxy
    set a := (cp (leafJoin (zSet x) (zSet y))).1
    set b := (cp (leafJoin (zSet x) (zSet y))).2
    set q := (symmDiff (zSet x) (zSet y)).min' hne with hq
    have hmxy : mm x y = q := (Finset.coe_min' hne).symm
    have hmab : mm a b = q := by rw [(leafJoin_eq_iff.mp hv).1, hmxy]
    have hmba : mm b a = q := by rw [mm_comm]; exact hmab
    have hqa : q ∉ zSet a := fun h => hnb ⟨q, hmab, h⟩
    have hqb : q ∈ zSet b := by
      by_contra h; exact hqa ((pos_mem hmab).mpr h)
    have hRv : Rcon lam r o c a b (j, n) = decide (usedP lam r o a b j n) := by
      classical
      unfold Rcon
      rw [if_neg hab]
      have hcond : condP lam r o a b j n := by
        refine ⟨hn0, ?_, ?_⟩
        · rcases mem_cone_of_vertex hab hxy hv with h | h
          · exact ⟨x, h.1, hcx⟩
          · exact ⟨y, h.2, hcy⟩
        · rcases mem_cone_of_vertex hab hxy hv with h | h
          · exact ⟨y, h.2, hcy⟩
          · exact ⟨x, h.1, hcx⟩
      simp only
      rw [if_pos hcond]
    refine ⟨fun h => ⟨hne, ?_⟩, fun ⟨_, h⟩ => ?_⟩
    · rw [hcx, hRv]
      rcases mem_cone_of_vertex hab hxy hv with hc | hc
      · have hy : q ∈ zSet y := ((mem_cone_iff hmba).mp hc.2 q le_rfl).mp hqb
        rw [decide_eq_true_iff, usedP_iff hn0 hB hab hc.1 hc.2 hcx hcy]
        exact ⟨fun _ => h, fun _ => hy⟩
      · have hy : q ∉ zSet y := fun h' => hqa (((mem_cone_iff hmab).mp hc.2 q le_rfl).mpr h')
        rw [decide_eq_true_iff, usedP_iff hn0 hB hab hc.2 hc.1 hcy hcx]
        exact ⟨fun h' => absurd h' hy, fun h' => absurd h (sto_asymm hO h')⟩
    · rw [hcx, hRv] at h
      rcases mem_cone_of_vertex hab hxy hv with hc | hc
      · have hy : q ∈ zSet y := ((mem_cone_iff hmba).mp hc.2 q le_rfl).mp hqb
        rw [decide_eq_true_iff, usedP_iff hn0 hB hab hc.1 hc.2 hcx hcy] at h
        exact h.mp hy
      · have hy : q ∉ zSet y := fun h' => hqa (((mem_cone_iff hmab).mp hc.2 q le_rfl).mpr h')
        rw [decide_eq_true_iff, usedP_iff hn0 hB hab hc.2 hc.1 hcy hcx] at h
        rcases sto_tot hO hxy with h1 | h1
        · exact h1
        · exact absurd (h.mpr h1) hy
  · have hyx := hrule y x (Ne.symm hxy) (Or.inl hgt)
    constructor
    · intro h; exact absurd hyx (sto_asymm hO h)
    · rintro (h | ⟨h, _⟩)
      · rcases h with h | ⟨h, _⟩
        · exact absurd h (not_lt.mpr hgt.le)
        · exact absurd h (ne_of_gt hgt)
      · exact absurd (Prod.ext_iff.mp h).1 (ne_of_gt hgt)

end Rule

end PhyloCSP.RIAux


set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.RIAux

lemma two_emb {x y : Z} (h : x ≠ y) : Function.Injective (![x, y] : Fin 2 → Z) := by
  intro i k hik
  fin_cases i <;> fin_cases k <;> simp_all [eq_comm]

end PhyloCSP.RIAux

open PhyloCSP PhyloCSP.RIAux in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → ℕ → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω j, IsStrictTotalOrder Z (fun a b => lt ω j a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω j a b => lt ω j (g a) (g b)) = P.map lt) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (π : Ω' → Ω), Measurable π ∧ P'.map π = P ∧
      ∃ (U : Ω' → Z → ℕ → ℝ × ℕ) (R : Ω' → Vtx → ℕ × ℕ → Bool)
        (α : Ω' → Measure (ℕ → ℝ × ℕ)) (ν : Ω' → Measure (ℕ × ℕ → Bool)),
        Measurable U ∧ Measurable R ∧ Measurable α ∧ Measurable ν ∧
        (∀ ω, IsProbabilityMeasure (α ω)) ∧ (∀ ω, IsProbabilityMeasure (ν ω)) ∧
        (∀ ω, (ν ω).map (fun s i => !s i) = ν ω) ∧
        (∀ (n m : ℕ) (x : Fin n ↪ Z) (v : Fin m ↪ Vtx),
          (∀ k, ∃ a b : Z, a ≠ b ∧ v k = leafJoin (zSet a) (zSet b)) →
          ∀ (A : Fin n → Set (ℕ → ℝ × ℕ)) (B : Fin m → Set (ℕ × ℕ → Bool)),
            (∀ i, MeasurableSet (A i)) → (∀ k, MeasurableSet (B k)) →
            ∀ W : Set (Measure (ℕ → ℝ × ℕ) × Measure (ℕ × ℕ → Bool)), MeasurableSet W →
              P' {ω | (α ω, ν ω) ∈ W ∧ (∀ i, U ω (x i) ∈ A i) ∧ ∀ k, R ω (v k) ∈ B k} =
                ∫⁻ ω in {ω | (α ω, ν ω) ∈ W}, (∏ i, α ω (A i)) * ∏ k, ν ω (B k) ∂P') ∧
        ∀ᵐ ω ∂P', ∀ (j : ℕ) (x y : Z), x ≠ y →
          (lt (π ω) j x y = true ↔ ruleZ (U ω) (R ω) j x y) := by
  -- Step 1: Theorem 9.5 for each order separately.
  have hmj : ∀ j, Measurable (fun ω => lt ω j) := fun j => (measurable_pi_apply j).comp hmeas
  have hinvj : ∀ j, ∀ g ∈ AutF,
      P.map (fun ω a b => lt ω j (g a) (g b)) = P.map (fun ω => lt ω j) := by
    intro j g hg
    have h := congrArg (Measure.map (fun o : OF => o j)) (hinv g hg)
    have h1 : (fun ω j a b => lt ω j (g a) (g b)) = Rg g ∘ lt := rfl
    rw [h1, Measure.map_map (measurable_pi_apply j) ((measurable_Rg g).comp hmeas),
      Measure.map_map (measurable_pi_apply j) hmeas] at h
    exact h
  have h95 := fun j => Supplement.theorem_9_5 P (fun ω => lt ω j) (hmj j)
    (fun ω => horder ω j) (hinvj j)
  choose lam r ord hlam hr _hord hprob _hr01 hjoint hrule hconv hequiv using h95
  -- Step 2: the good event.
  have hties : ∀ j, ∀ x y : Z, x ≠ y →
      ∀ᵐ ω ∂P, ¬ (r j (lt ω j) x = r j (lt ω j) y ∧
        amass (lam j (lt ω j)) (r j (lt ω j) x) = 0) := by
    intro j x y hxy
    rw [ae_iff]
    simp only [not_not]
    apply tie_null P (fun ω => lam j (lt ω j)) (fun ω => r j (lt ω j) x)
      (fun ω => r j (lt ω j) y) ((hlam j).comp (hmj j))
      ((measurable_pi_apply x).comp ((hr j).comp (hmj j)))
      ((measurable_pi_apply y).comp ((hr j).comp (hmj j))) (fun ω => (hprob j (lt ω j)).1)
    intro A0 A1 hA0 hA1 B hB
    have := hjoint j 2 ⟨![x, y], two_emb hxy⟩ ![A0, A1]
      (fun i => by fin_cases i <;> simpa) B hB
    simp only [Function.Embedding.coeFn_mk, Fin.forall_fin_two, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact this
  have hgood : ∀ᵐ ω ∂P, ∀ j,
      (∀ x y : Z, x ≠ y →
        (r j (lt ω j) x < r j (lt ω j) y ∨ ∃ t : ℝ, lam j (lt ω j) {t} ≠ 0 ∧
          r j (lt ω j) x = t ∧ r j (lt ω j) y = t ∧ ord j (lt ω j) t x y = true) →
        lt ω j x y = true) ∧
      (∀ t : ℝ, lam j (lt ω j) {t} ≠ 0 →
        IsStrictTotalOrder Z (fun a b => ord j (lt ω j) t a b = true) ∧
          IsConvexOrder fraisseRel (fun a b => ord j (lt ω j) t a b = true)) ∧
      (∀ x y : Z, x ≠ y → ¬ (r j (lt ω j) x = r j (lt ω j) y ∧
        amass (lam j (lt ω j)) (r j (lt ω j) x) = 0)) := by
    rw [ae_all_iff]
    intro j
    refine (hrule j).and ((hconv j).and ?_)
    rw [ae_all_iff]; intro x
    rw [ae_all_iff]; intro y
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall fun _ h => absurd hxy h
    · exact (hties j x y hxy).mono fun _ h _ => h
  have hblock : ∀ ω, (∀ j,
      (∀ x y : Z, x ≠ y →
        (r j (lt ω j) x < r j (lt ω j) y ∨ ∃ t : ℝ, lam j (lt ω j) {t} ≠ 0 ∧
          r j (lt ω j) x = t ∧ r j (lt ω j) y = t ∧ ord j (lt ω j) t x y = true) →
        lt ω j x y = true) ∧
      (∀ t : ℝ, lam j (lt ω j) {t} ≠ 0 →
        IsStrictTotalOrder Z (fun a b => ord j (lt ω j) t a b = true) ∧
          IsConvexOrder fraisseRel (fun a b => ord j (lt ω j) t a b = true)) ∧
      (∀ x y : Z, x ≠ y → ¬ (r j (lt ω j) x = r j (lt ω j) y ∧
        amass (lam j (lt ω j)) (r j (lt ω j) x) = 0))) → ∀ j, BlockJ lam r (lt ω) j := by
    intro ω hω j n hn a b hab z1 z1' z2 z2' h1 h1' h2 h2' c1 c1' c2 c2'
    haveI : IsProbabilityMeasure (lam j (lt ω j)) := (hprob j (lt ω j)).1
    exact class_block (lt ω j) (horder ω j) (lam j (lt ω j)) (r j (lt ω j)) (ord j (lt ω j))
      (hω j).1 (hω j).2.1 hn hab h1 h1' h2 h2' c1 c1' c2 c2'
  -- Step 3: the construction.
  let P' : Measure (Ω × CS) := P.prod coin
  have hfst : P'.map Prod.fst = P := by
    simp only [P']; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have lift : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ ω' ∂P', p ω'.1 := by
    intro p h
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [hfst]; exact h)
  let U : Ω × CS → Z → ℕ → ℝ × ℕ := fun ω' => Ucon lam r (lt ω'.1)
  let R' : Ω × CS → Z → Z → ℕ × ℕ → Bool := fun ω' => Rcon lam r (lt ω'.1) ω'.2
  have hU : Measurable U := (measurable_Ucon hlam hr).comp (hmeas.comp measurable_fst)
  have hR' : Measurable R' :=
    (measurable_Rcon hlam hr).comp ((hmeas.comp measurable_fst).prodMk measurable_snd)
  -- Step 4: hypotheses of Lemma 9.6.
  have hinv96 : ∀ g ∈ AutF,
      P'.map (fun ω => ((fun x => U ω (g x)), (fun a b => R' ω (g a) (g b)))) =
        P'.map (fun ω => (U ω, R' ω)) := by
    intro g hg
    let Ψ : OF × CS → (Z → ℕ → ℝ × ℕ) × (Z → Z → ℕ × ℕ → Bool) :=
      fun p => (Ucon lam r p.1, Rcon lam r p.1 p.2)
    have hΨ : Measurable Ψ :=
      ((measurable_Ucon hlam hr).comp measurable_fst).prodMk (measurable_Rcon hlam hr)
    have hae : ∀ᵐ ω ∂P, ∀ j, lam j (Rg g (lt ω) j) = lam j (lt ω j) ∧
        ∀ x, r j (Rg g (lt ω) j) x = r j (lt ω j) (g x) := by
      rw [ae_all_iff]; intro j
      exact (hequiv j g hg).mono fun ω h => ⟨h.1, h.2.1⟩
    have hcongr : (fun ω : Ω × CS => ((fun x => U ω (g x)), (fun a b => R' ω (g a) (g b))))
        =ᵐ[P'] Ψ ∘ Prod.map (Rg g ∘ lt) (tau g) := by
      filter_upwards [lift hae] with ω' hω'
      obtain ⟨e1, e2⟩ := Rcon_aut hg (lt ω'.1) ω'.2 (fun j => (hω' j).1) (fun j x => (hω' j).2 x)
      simp only [Function.comp, Prod.map, Ψ, U, R']
      rw [e1, e2]
    have hm1 : Measurable (Prod.map (Rg g ∘ lt) (tau g)) :=
      ((measurable_Rg g).comp hmeas).prodMap (measurable_tau g)
    rw [Measure.map_congr hcongr, ← Measure.map_map hΨ hm1]
    simp only [P']
    rw [← Measure.map_prod_map _ _ ((measurable_Rg g).comp hmeas) (measurable_tau g),
      coin_map_tau hg]
    have h2 : P.map (Rg g ∘ lt) = P.map lt := hinv g hg
    have h3 : (P.map lt).prod coin = (P.prod coin).map (Prod.map lt id) := by
      rw [← Measure.map_prod_map _ _ hmeas measurable_id, Measure.map_id]
    rw [h2, h3, Measure.map_map hΨ (hmeas.prodMap measurable_id)]
    rfl
  have hcompat : ∀ᵐ ω ∂P', ∀ a b a' b' : Z, a ≠ b → a' ≠ b' →
      leafJoin (zSet a) (zSet b) = leafJoin (zSet a') (zSet b') →
      R' ω a' b' = if a = a' ∨ VtxLt (leafJoin (zSet a) (zSet a')) (leafJoin (zSet a) (zSet b))
        then R' ω a b else fun i => !(R' ω a b i) := by
    filter_upwards [lift hgood] with ω' hω'
    intro a b a' b' hab hab' hv
    exact Rcon_compat (lt ω'.1) ω'.2 (hblock ω'.1 hω') (horder ω'.1) hab hab' hv
  obtain ⟨α, ν, hα, hν, hαp, hνp, hνs, hlaw⟩ := lemma_9_6 P' U R' hU hR' hinv96 hcompat
  -- Step 5: vertex states and the conclusion.
  let Rv : Ω × CS → Vtx → ℕ × ℕ → Bool := fun ω' w => R' ω' (cp w).1 (cp w).2
  have hRv : Measurable Rv := by
    refine measurable_pi_lambda _ fun w => ?_
    exact (measurable_pi_apply (cp w).2).comp ((measurable_pi_apply (cp w).1).comp hR')
  refine ⟨Ω × CS, inferInstance, P', inferInstance, Prod.fst, measurable_fst, hfst,
    U, Rv, α, ν, hU, hRv, hα, hν, hαp, hνp, hνs, ?_, ?_⟩
  · intro n m x v hv A B hA hB W hW
    have hp1 : ∀ k, (cp (v k)).1 ≠ (cp (v k)).2 := by
      intro k
      obtain ⟨a, b, hab, hk⟩ := hv k
      rw [hk]; exact (cp_spec hab).1
    have hp2 : ∀ k, leafJoin (zSet (cp (v k)).1) (zSet (cp (v k)).2) = v k := by
      intro k
      obtain ⟨a, b, hab, hk⟩ := hv k
      rw [hk]; exact (cp_spec hab).2.1
    have := hlaw n m x (fun k => cp (v k)) hp1 (fun k l hkl => by
      rw [hp2 k, hp2 l]; exact fun h => hkl (v.injective h)) A B hA hB W hW
    exact this
  · filter_upwards [lift hgood] with ω' hω'
    intro j x y hxy
    haveI : IsProbabilityMeasure (lam j (lt ω'.1 j)) := (hprob j (lt ω'.1 j)).1
    exact rule_pt (lt ω'.1) ω'.2 j (ord j (lt ω'.1 j)) (horder ω'.1 j) (hω' j).1
      (hblock ω'.1 hω' j) (hω' j).2.2 x y hxy
