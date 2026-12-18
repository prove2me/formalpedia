-- Prove2me | solution 1 for ProperEqExtensive.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:47:45.620168+00:00
-- url     : https://prove2.me/submissions/1f64a0e2-30a2-4cdb-9caf-03a4446c6a24

import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass
open ProperEqExtensive Filter Topology
noncomputable section
open Classical

-- Tree: basic LP and pure properties
private lemma pure_data (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    s ∈ T.seqPoly ∧ ∀ i, s i = 0 ∨ s i = 1 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨(Finset.mem_filter.mp hb).2, fun i => by simp [TFDP.toReal]⟩

private lemma lp_anc_depth (T : TFDP) {a b : Fin T.m} (h : T.Anc a b) :
    T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨j, hd, rfl⟩ := h
    exact ih.trans (T.depth_lt _ j hd).le

private lemma lp_anc_step (T : TFDP) {a b : Fin T.m} {j : Fin T.k}
    (hd : T.dec b = some j) (h : T.Anc a b) : a = b ∨ T.Anc a (T.parent j) := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, hc, k, hk, rfl⟩
  · exact .inl he.symm
  · obtain rfl := Option.some.inj (hd.symm.trans hk)
    exact .inr hc

-- Choose the action on the path to i when j occurs there, and an allowed action otherwise.
private lemma lp_choose (T : TFDP) (P : Fin T.m → Prop)
    (hup : ∀ b j, T.dec b = some j → P b → P (T.parent j))
    (hdown : ∀ j, P (T.parent j) → ∃ b, T.dec b = some j ∧ P b)
    (i : Fin T.m) (hi : P i) (j : Fin T.k) :
    ∃ a, T.dec a = some j ∧ (P (T.parent j) → P a) ∧
      ∀ b, T.Anc b i → T.dec b = some j → b = a := by
  induction i using (measure T.depth).wf.induction
  rename_i i ih
  cases hd : T.dec i with
  | none =>
    have h : ∃ a, T.dec a = some j ∧ (P (T.parent j) → P a) := by
      by_cases hp : P (T.parent j)
      · obtain ⟨a, ha, hpa⟩ := hdown j hp
        exact ⟨a, ha, fun _ => hpa⟩
      · obtain ⟨a, ha⟩ := T.actions_nonempty j
        exact ⟨a, ha, fun h => (hp h).elim⟩
    obtain ⟨a, ha, hpa⟩ := h
    refine ⟨a, ha, hpa, fun b hb hj => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hb with he | ⟨_, _, k, hk, _⟩
    · rw [← he, hd] at hj
      contradiction
    · rw [hd] at hk
      contradiction
  | some k =>
    by_cases he : k = j
    · subst k
      refine ⟨i, hd, fun _ => hi, fun b hb hj => ?_⟩
      rcases lp_anc_step T hd hb with h | h
      · exact h
      · exact ((T.depth_lt b j hj).not_ge (lp_anc_depth T h)).elim
    obtain ⟨a, ha, hpa, hs⟩ := ih (T.parent k) (T.depth_lt i k hd) (hup i k hd hi)
    refine ⟨a, ha, hpa, fun b hb hj => ?_⟩
    rcases lp_anc_step T hd hb with rfl | h
    · exact (he (Option.some.inj (hd.symm.trans hj))).elim
    · exact hs b h hj

private lemma lp_reach (T : TFDP) (P : Fin T.m → Prop) (hr : P T.root)
    (hup : ∀ b j, T.dec b = some j → P b → P (T.parent j))
    (hdown : ∀ j, P (T.parent j) → ∃ b, T.dec b = some j ∧ P b)
    (i : Fin T.m) (hi : P i) :
    ∃ s ∈ T.pure, s i = 1 ∧ ∀ b, s b = 1 → P b := by
  choose a ha using lp_choose T P hup hdown i hi
  let C (b : Fin T.m) := ∀ c, T.Anc c b → ∀ j, T.dec c = some j → c = a j
  have hroot : C T.root := by
    intro c hc j hd
    have hn := (T.dec_eq_none_iff T.root).2 rfl
    rcases Relation.ReflTransGen.cases_tail hc with he | ⟨_, _, k, hk, _⟩
    · rw [← he, hn] at hd
      contradiction
    · rw [hn] at hk
      contradiction
  have hstep (b : Fin T.m) (j : Fin T.k) (hd : T.dec b = some j) :
      C b ↔ C (T.parent j) ∧ b = a j := by
    constructor
    · intro h
      exact ⟨fun c hc => h c (Relation.ReflTransGen.tail hc ⟨j, hd, rfl⟩),
        h b Relation.ReflTransGen.refl j hd⟩
    · rintro ⟨h, he⟩ c hc k hk
      rcases lp_anc_step T hd hc with rfl | h'
      · obtain rfl := Option.some.inj (hd.symm.trans hk)
        exact he
      · exact h c h' k hk
  let s := T.toReal (fun b => decide (C b))
  have hs (b) : s b = if C b then 1 else 0 := by simp [s, TFDP.toReal]
  have hs1 (b) : s b = 1 ↔ C b := by simp [hs]
  have hf : s ∈ T.seqPoly := by
    refine ⟨(hs1 _).2 hroot, fun j => ?_, fun b => ?_⟩
    · have hj : a j ∈ T.acts j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha j).1⟩
      rw [Finset.sum_eq_single_of_mem _ hj]
      · simp [hs, hstep _ _ (ha j).1]
      · intro b hb hne
        have hd := (Finset.mem_filter.mp hb).2
        exact (hs b).trans (if_neg fun h => hne ((hstep b j hd).mp h).2)
    · rw [hs]
      split <;> norm_num
  refine ⟨s, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩,
    (hs1 _).2 (fun c hc j => (ha j).2.2 c hc), ?_⟩
  intro b
  rw [hs1]
  induction b using (measure T.depth).wf.induction
  rename_i b ih
  intro h
  cases hd : T.dec b with
  | none => rwa [(T.dec_eq_none_iff b).1 hd]
  | some j =>
    obtain ⟨hp, he⟩ := (hstep b j hd).mp h
    rw [he]
    exact (ha j).2.1 (ih _ (T.depth_lt b j hd) hp)

-- Remove a maximal multiple of a supported pure plan. The residual has smaller support
-- and still has the same mass at i and at the root, so it needs no normalization.
private lemma lp_flow_bound (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) (M : ℝ)
    (hM : ∀ s ∈ T.pure, s i = 1 → ip u s ≤ M) (x : Fin T.m → ℝ)
    (hx : ∀ b, 0 ≤ x b) (hf : ∀ j, x (T.parent j) = ∑ b ∈ T.acts j, x b)
    (hi : x i = x T.root) : ip u x ≤ x i * M := by
  let supp (z : Fin T.m → ℝ) := Finset.univ.filter fun b => 0 < z b
  induction x using (measure fun z => (supp z).card).wf.induction
  rename_i x ih
  have hle (b j) (hd : T.dec b = some j) : x b ≤ x (T.parent j) := by
    rw [hf]
    exact Finset.single_le_sum (fun c _ => hx c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  by_cases hr : 0 < x T.root
  · have hdown (j) (hp : 0 < x (T.parent j)) : ∃ b, T.dec b = some j ∧ 0 < x b := by
      by_contra! h
      rw [hf] at hp
      exact hp.not_ge (Finset.sum_nonpos fun b hb => h b (Finset.mem_filter.mp hb).2)
    obtain ⟨s, hs, hsi, hsub⟩ := lp_reach T (fun b => 0 < x b) hr
      (fun b j hd h => h.trans_le (hle b j hd)) hdown i (hi.symm ▸ hr)
    obtain ⟨⟨hsr, hsf, hsn⟩, hs01⟩ := pure_data T s hs
    obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun b => s b = 1).exists_min_image x
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
    have hsk := (Finset.mem_filter.mp hk).2
    have hpos := hsub k hsk
    let y (b) := x b - x k * s b
    have hy (b) : 0 ≤ y b := by
      apply sub_nonneg.mpr
      rcases hs01 b with hb | hb
      · simpa [hb] using hx b
      · rw [hb, mul_one]
        exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hyf (j) : y (T.parent j) = ∑ b ∈ T.acts j, y b := by
      simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hf j, ← hsf j]
    have hyi : y i = y T.root := by simp [y, hsi, hsr, hi]
    have hlt : (supp y).card < (supp x).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨k, ?_, ?_⟩
      · intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans_le
          (sub_le_self _ (mul_nonneg hpos.le (hsn b)))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · simp [supp, y, hsk]
    have hrec := ih y hlt hy hyf hyi
    have hip : ip u y = ip u x - x k * ip u s := by
      unfold ip
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by dsimp [y]; ring
    rw [hip, show y i = x i - x k by simp [y, hsi]] at hrec
    linarith only [hrec, mul_le_mul_of_nonneg_left (hM s hs hsi) hpos.le]
  · have hz (b) : x b = 0 := by
      apply le_antisymm _ (hx b)
      induction b using (measure T.depth).wf.induction
      rename_i b ihb
      cases hd : T.dec b with
      | none => rw [(T.dec_eq_none_iff b).1 hd]; exact le_of_not_gt hr
      | some j => exact (hle b j hd).trans (ihb _ (T.depth_lt b j hd))
    simp [ip, hz]

private lemma best_data (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) :
    (∃ s ∈ T.pure, s i = 1 ∧ ip u s = T.ustar u i) ∧
    ∀ s ∈ T.pure, s i = 1 → ip u s ≤ T.ustar u i := by
  obtain ⟨t, ht, hti, _⟩ := lp_reach T (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun j _ => (T.actions_nonempty j).imp fun _ h => ⟨h, trivial⟩) i trivial
  obtain ⟨s, hs, hmax⟩ := (T.pureThrough i).exists_max_image (ip u)
    ⟨t, Finset.mem_filter.mpr ⟨ht, hti⟩⟩
  obtain ⟨hsp, hsi⟩ := Finset.mem_filter.mp hs
  have hM : ∀ t ∈ T.pure, t i = 1 → ip u t ≤ ip u s := fun t ht hti =>
    hmax t (Finset.mem_filter.mpr ⟨ht, hti⟩)
  have he : T.ustar u i = ip u s := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨s, ⟨(pure_data T s hsp).1, hsi⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, ⟨⟨hr, hf, hx⟩, hi⟩, rfl⟩
    simpa only [hi, one_mul] using lp_flow_bound T u i (ip u s) hM x hx hf (hi.trans hr.symm)
  rw [he]
  exact ⟨⟨s, hsp, hsi, rfl⟩, hM⟩

private lemma splice_step (T : TFDP) (x : Fin T.m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, x (T.parent j) = ∑ a ∈ T.acts j, x a)
    {a : Fin T.m} {j : Fin T.k} (h : T.dec a = some j) : x a ≤ x (T.parent j) := by
  rw [hf]
  exact Finset.single_le_sum (f := x) (fun b _ => hx b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private lemma splice_path (T : TFDP) (x : Fin T.m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, x (T.parent j) = ∑ a ∈ T.acts j, x a)
    {a b : Fin T.m} (h : T.Anc a b) : x b ≤ x a := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨j, hj, rfl⟩ := e
    exact (splice_step T x hx hf hj).trans ih

private lemma splice_depth (T : TFDP) {j : Fin T.k} {a : Fin T.m} (h : T.InSub j a) :
    T.depth (T.parent j) < T.depth a ∧ a ≠ T.root := by
  obtain ⟨b, hb, hab⟩ := h
  have hn : ∀ (c : Fin T.m) (k : Fin T.k), T.dec c = some k → c ≠ T.root := by
    intro c k hc he
    rw [(T.dec_eq_none_iff c).mpr he] at hc
    contradiction
  induction hab with
  | refl => exact ⟨T.depth_lt _ _ hb, hn _ _ hb⟩
  | tail _ e ih =>
    obtain ⟨k, hk, rfl⟩ := e
    exact ⟨ih.1.trans (T.depth_lt _ _ hk), hn _ _ hk⟩

private lemma splice_child (T : TFDP) {j k : Fin T.k} {a : Fin T.m} (ha : a ∈ T.acts k) :
    T.InSub j a ↔ k = j ∨ T.InSub j (T.parent k) := by
  have hd := (Finset.mem_filter.mp ha).2
  constructor
  · rintro ⟨b, hb, hab⟩
    cases hab with
    | refl => exact Or.inl (Option.some.inj (hd.symm.trans hb))
    | tail hp e =>
      obtain ⟨l, hl, he⟩ := e
      have : l = k := Option.some.inj (hl.symm.trans hd)
      subst l
      rw [he]
      exact Or.inr ⟨b, hb, hp⟩
  · rintro (rfl | ⟨b, hb, hp⟩)
    · exact ⟨a, hd, .refl⟩
    · exact ⟨b, hb, Relation.ReflTransGen.tail hp ⟨k, hd, rfl⟩⟩

private def splice_at (T : TFDP) (j : Fin T.k) (s t : Fin T.m → ℝ) (a : Fin T.m) :=
  if T.InSub j a then t a else s a

private lemma splice_pure (T : TFDP) (j : Fin T.k) (s t : Fin T.m → ℝ)
    (hs : s ∈ T.pure) (ht : t ∈ T.pure) (he : s (T.parent j) = t (T.parent j)) :
    splice_at T j s t ∈ T.pure := by
  obtain ⟨⟨hsr, hsf, hsn⟩, hsb⟩ := pure_data T s hs
  obtain ⟨⟨_, htf, htn⟩, htb⟩ := pure_data T t ht
  let w := splice_at T j s t
  have hw : w ∈ T.seqPoly := by
    refine ⟨?_, ?_, ?_⟩
    · have hr : ¬ T.InSub j T.root := fun h => (splice_depth T h).2 rfl
      simpa [w, splice_at, hr] using hsr
    · intro k
      by_cases h : k = j ∨ T.InSub j (T.parent k)
      · calc
          w (T.parent k) = t (T.parent k) := by
            unfold w splice_at
            split
            · rfl
            · obtain rfl | h' := h
              · exact he
              · contradiction
          _ = _ := (htf k).trans (Finset.sum_congr rfl (fun a ha =>
            (if_pos ((splice_child T ha).mpr h)).symm))
      · have hn : ¬ T.InSub j (T.parent k) := fun hp => h (.inr hp)
        calc
          w (T.parent k) = s (T.parent k) := if_neg hn
          _ = _ := (hsf k).trans (Finset.sum_congr rfl (fun a ha =>
            (if_neg (mt (splice_child T ha).mp h)).symm))
    · intro a
      unfold w splice_at
      split <;> [exact htn a; exact hsn a]
  let b := fun a => decide (w a = 1)
  have hb : T.toReal b = w := by
    funext a
    have h : w a = 0 ∨ w a = 1 := by
      unfold w splice_at
      split <;> [exact htb a; exact hsb a]
    rcases h with h | h <;> simp [TFDP.toReal, b, h]
  exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm ▸ hw⟩, hb⟩

private lemma splice_unique (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {j : Fin T.k} {a b : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (hsa : s a = 1) (hsb : s b = 1) : a = b := by
  obtain ⟨⟨_, hf, hn⟩, hbit⟩ := pure_data T s hs
  by_contra hne
  have hle := Finset.single_le_sum (f := s) (fun c _ => hn c) (Finset.mem_erase.mpr ⟨hne, ha⟩)
  have he := Finset.sum_erase_add (T.acts j) s hb
  rw [← hf] at he
  rcases hbit (T.parent j) with h | h <;> linarith

private lemma splice_parent (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {j : Fin T.k} {a : Fin T.m} (ha : a ∈ T.acts j) (hsa : s a = 1) :
    s (T.parent j) = 1 := by
  obtain ⟨⟨_, hf, hn⟩, hbit⟩ := pure_data T s hs
  have hle := splice_step T s hn hf (Finset.mem_filter.mp ha).2
  exact (hbit _).resolve_left (by intro h; linarith)

private lemma supported_best
    (T : TFDP) (u : Fin T.m → ℝ) (y : Fin T.m → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hf : ∀ j, y (T.parent j) = ∑ i ∈ T.acts j, y i)
    (i : Fin T.m) (hi : 0 < y i)
    (hmin : ∀ j, 0 < y j → T.ustar u i ≤ T.ustar u j)
    (hhigh : ∀ j, T.ustar u i < T.ustar u j → 0 < y j) :
    ∃ s ∈ T.pure, s i = 1 ∧ ip u s = T.ustar u i ∧ ∀ j, s j = 1 → 0 < y j := by
  have hr : 0 < y T.root := by
    obtain ⟨b, hb, hleast⟩ := Finset.exists_min_image
      (Finset.univ.filter fun a => 0 < y a) T.depth
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hpos := (Finset.mem_filter.mp hb).2
    cases hd : T.dec b with
    | none => rwa [← (T.dec_eq_none_iff b).mp hd]
    | some j =>
      have hp := hpos.trans_le (splice_step T y hy hf hd)
      exact False.elim ((T.depth_lt b j hd).not_ge
        (hleast _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))
  let d := fun j => T.depth (T.parent j)
  have build : ∀ S : Finset (Fin T.k),
      (∀ j ∈ S, ∀ k, d k < d j → k ∈ S) →
      ∃ s ∈ T.pure, s i = 1 ∧ ip u s = T.ustar u i ∧
        ∀ j ∈ S, ∀ a ∈ T.acts j, s a = 1 → 0 < y a := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hclosed
      rcases S.eq_empty_or_nonempty with rfl | hS
      · obtain ⟨s, hs, hsi, hsu⟩ := (best_data T u i).1
        exact ⟨s, hs, hsi, hsu, by simp⟩
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S d hS
      obtain ⟨s, hs, hsi, hsu, hgood⟩ := ih (S.erase j) (Finset.erase_ssubset hj) (by
        intro k hk l hlt
        have hk' := (Finset.mem_erase.mp hk).2
        exact Finset.mem_erase.mpr ⟨ne_of_apply_ne d (hlt.trans_le (hmax k hk')).ne,
          hclosed k hk' l hlt⟩)
      by_cases ok : ∀ a ∈ T.acts j, s a = 1 → 0 < y a
      · refine ⟨s, hs, hsi, hsu, ?_⟩
        intro k hk
        by_cases he : k = j
        · rwa [he]
        exact hgood k (Finset.mem_erase.mpr ⟨he, hk⟩)
      push Not at ok
      obtain ⟨a, ha, hsa, hya⟩ := ok
      have hsp := splice_parent T hs ha hsa
      have hyp : 0 < y (T.parent j) := by
        cases hd : T.dec (T.parent j) with
        | none => rwa [(T.dec_eq_none_iff _).mp hd]
        | some k =>
          have hlt : d k < d j := T.depth_lt _ _ hd
          exact hgood k (Finset.mem_erase.mpr ⟨ne_of_apply_ne d hlt.ne, hclosed j hj k hlt⟩)
            _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩) hsp
      have hout : ¬ T.InSub j i := by
        rintro ⟨b, hb, hbi⟩
        obtain ⟨⟨_, hsf, hsn⟩, hbit⟩ := pure_data T s hs
        have hle := splice_path T s hsn hsf hbi
        have hsb : s b = 1 := (hbit b).resolve_left (by intro h; linarith)
        have he := splice_unique T hs ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) hsa hsb
        subst b
        exact hya.not_gt (hi.trans_le (splice_path T y hy hf hbi))
      obtain ⟨t, ht, htp, htu, htgood⟩ :
          ∃ t ∈ T.pure, t (T.parent j) = 1 ∧ ip u t = T.ustar u (T.parent j) ∧
            ∀ b ∈ T.acts j, t b = 1 → 0 < y b := by
        rcases (hmin _ hyp).lt_or_eq with hlt | he
        · obtain ⟨t, ht, htp, htu⟩ := (best_data T u (T.parent j)).1
          refine ⟨t, ht, htp, htu, fun b _ htb => hhigh b ?_⟩
          exact hlt.trans_le (htu ▸ (best_data T u b).2 t ht htb)
        · rw [hf] at hyp
          obtain ⟨b, hb, hyb⟩ : ∃ b ∈ T.acts j, 0 < y b := by
            by_contra! h
            exact hyp.not_ge (Finset.sum_nonpos h)
          obtain ⟨t, ht, htb, htu⟩ := (best_data T u b).1
          have htp := splice_parent T ht hb htb
          refine ⟨t, ht, htp, le_antisymm ((best_data T u _).2 t ht htp) ?_, ?_⟩
          · rw [← he, htu]
            exact hmin _ hyb
          · intro c hc htc
            rwa [splice_unique T ht hc hb htc htb]
      have hw := splice_pure T j s t hs ht (hsp.trans htp.symm)
      have hv := splice_pure T j t s ht hs (htp.trans hsp.symm)
      have hwi : splice_at T j s t i = 1 := (if_neg hout).trans hsi
      have hvp : splice_at T j t s (T.parent j) = 1 := by
        unfold splice_at
        split <;> assumption
      refine ⟨_, hw, hwi, ?_, ?_⟩
      · have hadd : ip u (splice_at T j s t) + ip u (splice_at T j t s) = ip u s + ip u t := by
          unfold ip
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          unfold splice_at
          split <;> ring
        apply le_antisymm ((best_data T u i).2 _ hw hwi)
        linarith only [hadd, hsu, htu, (best_data T u (T.parent j)).2 _ hv hvp]
      · intro k hk b hb
        unfold splice_at
        by_cases he : k = j
        · subst k
          rw [if_pos ((splice_child T hb).mpr (.inl rfl))]
          exact htgood b hb
        · have hn : ¬ T.InSub j (T.parent k) := fun h =>
            (splice_depth T h).1.not_ge (hmax k hk)
          rw [if_neg (mt (splice_child T hb).mp (not_or.mpr ⟨he, hn⟩))]
          exact hgood k (Finset.mem_erase.mpr ⟨he, hk⟩) b hb
  obtain ⟨s, hs, hsi, hsu, hgood⟩ := build Finset.univ (by simp)
  refine ⟨s, hs, hsi, hsu, ?_⟩
  intro a hsa
  cases hd : T.dec a with
  | none => rwa [(T.dec_eq_none_iff a).mp hd]
  | some j =>
    exact hgood j (Finset.mem_univ _) a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩) hsa

private lemma reserve
    (T : TFDP) (u : Fin T.m → ℝ) (x : Fin T.m → ℝ) (ε : ℝ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hx : T.IsSeqProperBR u (T.epsHat ε) x) :
    ∃ r : (Fin T.m → ℝ) → ℝ, (∀ s ∈ T.pure, 0 < r s) ∧
    (∀ i, (∑ s ∈ T.pure, r s * s i) ≤ x i / 2) ∧
    ∀ s ∈ T.pure, ∀ t ∈ T.pure, ip u s < ip u t →
      r s ≤ ε * r t ∧ ∀ i, T.ustar u i = ip u s → r s + x i ≤ ε * r t := by
  have hN : 0 < (T.nPure : ℝ) := by
    obtain ⟨s, hs, _⟩ := (best_data T u T.root).1
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩)
  have hmin : ∀ s ∈ T.pure, ∃ j, ip u s ≤ T.ustar u j ∧
      ∀ i, ip u s ≤ T.ustar u i → x j ≤ x i := by
    intro s hs
    let I := Finset.univ.filter (fun i => ip u s ≤ T.ustar u i)
    have hI : I.Nonempty := ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (best_data T u T.root).2 s hs (pure_data T s hs).1.1⟩⟩
    obtain ⟨j, hj, hleast⟩ := I.exists_min_image x hI
    exact ⟨j, (Finset.mem_filter.mp hj).2, fun i hi =>
      hleast i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  let : Nonempty (Fin T.m) := ⟨T.root⟩
  choose! j hqual hleast using hmin
  let higher := fun s => T.pure.filter (fun t => ip u s < ip u t)
  let k := fun s => (higher s).card
  have hk : ∀ s ∈ T.pure, k s < T.nPure := by
    intro s hs
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    exact ⟨s, hs, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  let D := 2 * (T.nPure : ℝ) ^ 2
  have hD : 0 < D := by unfold D; positivity
  let R := fun s => ε ^ k s / D * x (j s)
  have hR : ∀ s, 0 < R s := fun s =>
    mul_pos (div_pos (pow_pos he _) hD) (hx.2.1 _)
  let r := fun s => R s * ((T.nPure : ℝ) - k s)
  have hdiff : ∀ s ∈ T.pure, 0 < (T.nPure : ℝ) - k s := fun s hs =>
    sub_pos.mpr (Nat.cast_lt.mpr (hk s hs))
  refine ⟨r, fun s hs => mul_pos (hR s) (hdiff s hs), ?_, ?_⟩
  · intro i
    have hi := hx.2.1 i
    calc
      ∑ s ∈ T.pure, r s * s i ≤ ∑ _s ∈ T.pure, 1 / D * x i * T.nPure := by
        refine Finset.sum_le_sum fun s hs => ?_
        rcases (pure_data T s hs).2 i with h | h
        · rw [h, mul_zero]
          positivity
        rw [h, mul_one]
        have hRle : R s ≤ 1 / D * x i :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) hD.le)
            (hleast s hs i ((best_data T u i).2 s hs h)) (hx.2.1 _).le (by positivity)
        exact mul_le_mul hRle (sub_le_self _ (Nat.cast_nonneg _)) (hdiff s hs).le
          (by positivity)
      _ = x i / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (T.nPure : ℝ) * (1 / D * x i * T.nPure) = x i / 2
        unfold D
        field_simp
  · intro s hs t ht hst
    have hkt : k t + 1 ≤ k s := by
      apply Nat.succ_le_of_lt
      apply Finset.card_lt_card
      have hsub : higher t ⊆ higher s := by
        intro v hv
        obtain ⟨hv, htv⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv, hst.trans htv⟩
      exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨t,
        Finset.mem_filter.mpr ⟨ht, hst⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    have heR : ε * R t = ε ^ (k t + 1) / D * x (j t) := by
      unfold R
      rw [pow_succ', mul_div_assoc, mul_assoc]
    have hRle : R s ≤ ε * R t := by
      rw [heR]
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_of_le_one he.le he1 hkt) hD.le)
        (hleast s hs (j t) (hst.le.trans (hqual t ht))) (hx.2.1 _).le (by positivity)
    have hgap : r s + ε * R t ≤ ε * r t := by
      have hk' : (k t : ℝ) + 1 ≤ k s := by exact_mod_cast hkt
      calc
        r s + ε * R t ≤ ε * R t * ((T.nPure : ℝ) - k s) + ε * R t :=
          add_le_add_left (mul_le_mul_of_nonneg_right hRle (hdiff s hs).le) _
        _ = ε * R t * ((T.nPure : ℝ) - k s + 1) := by rw [mul_add, mul_one]
        _ ≤ ε * R t * ((T.nPure : ℝ) - k t) :=
          mul_le_mul_of_nonneg_left (by linarith only [hk']) (mul_pos he (hR t)).le
        _ = ε * r t := mul_assoc _ _ _
    refine ⟨(le_add_of_nonneg_right (mul_pos he (hR t)).le).trans hgap, ?_⟩
    intro i hi
    have hm : (1 : ℝ) ≤ T.m := by exact_mod_cast Nat.zero_lt_of_lt T.root.isLt
    have hden : D ≤ 8 * (T.nPure : ℝ) ^ 2 * T.m := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hm)
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) (sq_nonneg _)
    have hxi : x i ≤ ε * R t := by
      rw [heR]
      apply (hx.2.2 i (j t) (hi.trans_lt (hst.trans_le (hqual t ht)))).trans
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ (by positivity) (pow_le_pow_of_le_one he.le he1
          (Nat.succ_le_succ (hk t ht).le)) hD hden) (hx.2.1 _).le
    exact (add_le_add_right hxi _).trans hgap

private lemma forward_br (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (he : 0 < ε)
    (h : T.epsHat ε * T.nPure ≤ ε) (x : Fin T.m → ℝ)
    (hx : IsEpsProperBRVert T.pure u (T.epsHat ε) x) : T.IsSeqProperBR u ε x := by
  obtain ⟨w,hw,hw1,rfl,hord⟩ := hx
  have nn (i) (s) (hs : s ∈ T.pure) : 0 ≤ w s * s i :=
    mul_nonneg (hw s hs).le ((pure_data T s hs).1.2.2 i)
  have lower (i) (s) (hs : s ∈ T.pure) (hi : s i = 1) :
      w s ≤ (∑ t ∈ T.pure, w t • t) i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [hi, mul_one] using Finset.single_le_sum (f := fun t => w t * t i) (nn i) hs
  have pos (i) : 0 < (∑ t ∈ T.pure, w t • t) i := by
    obtain ⟨s,hs,hi,_⟩ := (best_data T u i).1
    exact (hw s hs).trans_le (lower i s hs hi)
  refine ⟨⟨?_, ?_, fun i => (pos i).le⟩, pos, ?_⟩
  · rw [Finset.sum_apply, ← hw1]
    apply Finset.sum_congr rfl
    intro s hs
    simp [(pure_data T s hs).1.1]
  · intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm (s := T.acts j)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [(pure_data T s hs).1.2.1 j, Finset.mul_sum]
  intro i j hij
  obtain ⟨t,ht,hj,hu⟩ := (best_data T u j).1
  have hn : 0 ≤ T.epsHat ε := by unfold TFDP.epsHat; positivity
  calc
    _ ≤ ∑ _s ∈ T.pure, T.epsHat ε * w t := by
      rw [Finset.sum_apply]
      apply Finset.sum_le_sum
      intro s hs
      rw [Pi.smul_apply, smul_eq_mul]
      rcases (pure_data T s hs).2 i with h0 | h1
      · rw [h0, mul_zero]; exact mul_nonneg hn (hw t ht).le
      rw [h1, mul_one]
      exact hord s hs t ht (((best_data T u i).2 s hs h1).trans_lt (hij.trans_eq hu.symm))
    _ = T.epsHat ε * T.nPure * w t := by
      rw [Finset.sum_const, nsmul_eq_mul, TFDP.nPure]; ring
    _ ≤ ε * (∑ t ∈ T.pure, w t • t) j :=
      mul_le_mul h (lower j t ht hj) (hw t ht).le he.le

-- Decompose the residual flow, removing a supported optimizer through a
-- lowest-value active sequence. Each step exhausts at least one coordinate.
private def liveSeq (T : TFDP) (y : Fin T.m → ℝ) := Finset.univ.filter (fun i => 0 < y i)

private lemma peel (T : TFDP) (u : Fin T.m → ℝ) (x : Fin T.m → ℝ) (δ : ℝ)
    (hd : 0 < δ) (hx : ∀ i, 0 < x i)
    (ho : ∀ i j, T.ustar u i < T.ustar u j → x i ≤ δ * x j)
    (y : Fin T.m → ℝ) (hy : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i)
    (hf : ∀ j, y (T.parent j) = ∑ i ∈ T.acts j, y i)
    (keep : ∀ i j, 0 < y i → T.ustar u i < T.ustar u j →
      ((liveSeq T y).card : ℝ) * (δ * x j) ≤ y j) :
    ∃ w : (Fin T.m → ℝ) → ℝ, (∀ s ∈ T.pure, 0 ≤ w s) ∧
      (∀ j, y j = ∑ s ∈ T.pure, w s * s j) ∧
      ∀ s ∈ T.pure, 0 < w s → ∃ i, s i = 1 ∧ ip u s = T.ustar u i := by
  induction n : (liveSeq T y).card using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases hem : (liveSeq T y).Nonempty
    case neg =>
      refine ⟨fun _ => 0, fun _ _ => le_rfl, fun j => ?_, fun _ _ h => (lt_irrefl _ h).elim⟩
      have : ¬ 0 < y j := fun h => hem ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      simp [le_antisymm (not_lt.mp this) (hy j)]
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ (T.ustar u) hem
    have hi' := (Finset.mem_filter.mp hi).2
    have high (j) (hij : T.ustar u i < T.ustar u j) : 0 < y j :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hem)) (mul_pos hd (hx j)))
        (keep i j hi' hij)
    obtain ⟨s,hs,hsi,hval,hlive⟩ := supported_best T u y hy hf i hi'
      (fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)) high
    obtain ⟨hsflow,hbit⟩ := pure_data T s hs
    obtain ⟨k,hk,hkmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun j => s j = 1)) y
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
    have hk' := (Finset.mem_filter.mp hk).2
    have hkp := hlive k hk'
    have hki : y k ≤ y i := hkmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩)
    let z := fun j => y j - y k * s j
    have hz (j) : 0 ≤ z j := by
      unfold z
      rcases hbit j with h | h
      · simpa [h] using hy j
      · rw [h, mul_one]; exact sub_nonneg.mpr (hkmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have zy (j) : z j ≤ y j := sub_le_self _ (mul_nonneg hkp.le (hsflow.2.2 j))
    have zf (j) : z (T.parent j) = ∑ r ∈ T.acts j, z r := by
      simp only [z, hf j, hsflow.2.1 j, Finset.mul_sum, Finset.sum_sub_distrib]
    have small : (liveSeq T z).card < (liveSeq T y).card := by
      apply Finset.card_lt_card
      constructor
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2).trans_le (zy j)⟩
      · intro h
        have eq : 0 < z k := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkp⟩))).2
        simp [z, hk'] at eq
    have inv (a b) (ha : 0 < z a) (hab : T.ustar u a < T.ustar u b) :
        ((liveSeq T z).card : ℝ) * (δ * x b) ≤ z b := by
      have ya := ha.trans_le (zy a)
      have hib := (hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ya⟩)).trans_lt hab
      have cost : y k * s b ≤ δ * x b := by
        rcases hbit b with h | h
        · rw [h, mul_zero]; exact (mul_pos hd (hx b)).le
        · rw [h, mul_one]; exact hki.trans ((hyx i).trans (ho i b hib))
      have hc : ((liveSeq T z).card : ℝ) + 1 ≤ (liveSeq T y).card := by exact_mod_cast small
      have := (mul_le_mul_of_nonneg_right hc (mul_pos hd (hx b)).le).trans (keep a b ya hab)
      unfold z
      linarith only [cost, this]
    obtain ⟨w,hw,hwz,hwgood⟩ := ih _ (small.trans_eq n) z hz (fun j => (zy j).trans (hyx j)) zf inv rfl
    refine ⟨fun t => w t + if t = s then y k else 0, fun t ht => add_nonneg (hw t ht) ?_, ?_, ?_⟩
    · split <;> first | exact hkp.le | exact le_rfl
    · intro j
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hs, ← hwz]
      unfold z
      ring
    · intro t ht hp
      by_cases e : t = s
      · subst t; exact ⟨i,hsi,hval⟩
      · exact hwgood t ht (by simpa [e] using hp)

private lemma reverse_br (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (he : 0 < ε)
    (he1 : ε ≤ 1) (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u (T.epsHat ε) x) :
    IsEpsProperBRVert T.pure u ε x := by
  obtain ⟨r,hr,hhalf,hmargin⟩ := reserve T u x ε he he1 hx
  have hm : (0 : ℝ) < T.m := Nat.cast_pos.mpr (Fin.pos T.root)
  have hn : (0 : ℝ) < T.nPure := by
    obtain ⟨s,hs,_⟩ := (best_data T u T.root).1
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s,hs⟩)
  have hd : 0 < T.epsHat ε := by unfold TFDP.epsHat; positivity
  have bound : T.m * T.epsHat ε ≤ (1:ℝ)/2 := by
    have hn1 : (1 : ℝ) ≤ T.nPure := by
      exact_mod_cast Nat.cast_pos.mp hn
    have hpow : ε ^ (T.nPure + 1) ≤ 1 := pow_le_one₀ he.le he1
    unfold TFDP.epsHat
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hbig : (1:ℝ) ≤ 4 * (T.nPure:ℝ)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left (hpow.trans hbig) hm.le]
  let y := fun i => x i - ∑ s ∈ T.pure, r s * s i
  have half (i) : x i / 2 ≤ y i := by unfold y; linarith [hhalf i]
  have hy (i) : 0 ≤ y i := le_trans (half_pos (hx.2.1 i)).le (half i)
  have hyx (i) : y i ≤ x i := sub_le_self _ (Finset.sum_nonneg fun s hs =>
    mul_nonneg (hr s hs).le ((pure_data T s hs).1.2.2 i))
  have yf (j) : y (T.parent j) = ∑ i ∈ T.acts j, y i := by
    unfold y
    rw [hx.1.2.1 j, Finset.sum_sub_distrib, Finset.sum_comm (s := T.acts j)]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    rw [(pure_data T s hs).1.2.1 j, Finset.mul_sum]
  have init (i j) (_ : 0 < y i) (_ : T.ustar u i < T.ustar u j) :
      ((liveSeq T y).card : ℝ) * (T.epsHat ε * x j) ≤ y j := by
    have hc : ((liveSeq T y).card : ℝ) ≤ T.m := by
      exact_mod_cast (show (liveSeq T y).card ≤ T.m by
        simpa using Finset.card_le_univ (liveSeq T y))
    rw [← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hc hd.le).trans bound) (hx.2.1 j).le) ?_
    linarith [half j]
  obtain ⟨w,hw,hwrep,hgood⟩ :=
    peel T u x _ hd hx.2.1 hx.2.2 y hy hyx yf init
  have rep (i) : x i = ∑ s ∈ T.pure, (r s + w s) * s i := by
    simp only [add_mul, Finset.sum_add_distrib, ← hwrep, y]
    ring
  refine ⟨fun s => r s + w s, fun s hs => add_pos_of_pos_of_nonneg (hr s hs) (hw s hs),
    ?_, ?_, ?_⟩
  · calc
      _ = ∑ s ∈ T.pure, (r s + w s) * s T.root := by
        exact Finset.sum_congr rfl fun s hs => by rw [(pure_data T s hs).1.1, mul_one]
      _ = 1 := (rep T.root).symm.trans hx.1.1
  · funext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using rep i
  intro s hs t ht hst
  obtain ⟨hweak,hstrong⟩ := hmargin s hs t ht hst
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw t ht)) he.le)
  rcases (hw s hs).eq_or_lt with hz | hp
  · simpa only [← hz, add_zero] using hweak
  obtain ⟨i,hi,hval⟩ := hgood s hs hp
  have hiw : w s ≤ y i := by
    rw [hwrep i]
    simpa only [hi, mul_one] using Finset.single_le_sum (f := fun t => w t * t i)
      (fun t ht => mul_nonneg (hw t ht) ((pure_data T t ht).1.2.2 i)) hs
  exact (add_le_add le_rfl (hiw.trans (hyx i))).trans (hstrong i hval.symm)

private lemma bridge_group {α κ : Type} [Fintype κ] [DecidableEq κ]
    (l : List α) (k : α → κ) (c : α → ℝ) (v : κ → ℝ) :
    ip (fun σ => ((l.filter (fun t => k t = σ)).map c).sum) v =
      (l.map fun t => c t * v (k t)).sum := by
  unfold ip
  induction l with
  | nil => simp
  | cons t l ih =>
    have step (σ : κ) :
        (((t :: l).filter (fun z => k z = σ)).map c).sum =
          (if k t = σ then c t else 0) + ((l.filter (fun z => k z = σ)).map c).sum := by
      by_cases h : k t = σ <;> simp [h]
    simp only [step, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp [ite_mul]

private lemma bridge_expected (Γ : EFG) (π : ∀ i, ↥(Γ.toVGame.V i) → ℝ) (i : Fin Γ.n) :
    Γ.toVGame.toNF.expUtil i π = Γ.U i (Γ.toVGame.expect π) := by
  let _ : DecidableEq (Fin Γ.n) := Classical.typeDecidableEq _
  change (∑ s : ∀ j, ↥(Γ.toVGame.V j), (∏ j, π j (s j)) * Γ.U i (fun j => (s j).val)) = _
  unfold EFG.U
  generalize Γ.terms = l
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    have hp : (∏ j, Γ.toVGame.expect π j (t.seq j)) =
        ∑ s : ∀ j, ↥(Γ.toVGame.V j), ∏ j, π j (s j) * (s j).val (t.seq j) := by
      simpa only [VGame.expect, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (Fintype.prod_sum (fun j (a : ↥(Γ.toVGame.V j)) => π j a * a.val (t.seq j)))
    rw [hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_mul_distrib, mul_left_comm]

private lemma bridge_dev (Γ : EFG) (π : ∀ i, ↥(Γ.toVGame.V i) → ℝ)
    (i : Fin Γ.n) (a : ↥(Γ.toVGame.V i)) :
    Γ.toVGame.toNF.devUtil i a π = ip (Γ.uvec i (Γ.toVGame.expect π)) a.val := by
  unfold NFGame.devUtil
  rw [bridge_expected]
  unfold EFG.U EFG.uvec
  rw [bridge_group Γ.terms (fun t => t.seq i)
    (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, Γ.toVGame.expect π j (t.seq j))]
  congr 1
  apply List.map_congr_left
  intro t _
  suffices h : ∀ q : ∀ j, ↥(Γ.toVGame.V j) → ℝ, q i = pureMixed a →
      (∀ j, j ≠ i → q j = π j) →
      (t.pay i : ℝ) * (∏ j, Γ.toVGame.expect q j (t.seq j)) =
        (t.pay i : ℝ) * (∏ j ∈ Finset.univ.erase i, Γ.toVGame.expect π j (t.seq j)) *
          a.val (t.seq i) by
    let _ : DecidableEq (Fin Γ.n) := fun j k => Classical.propDecidable (j = k)
    apply h
    · rw [Function.update_self]
    · intro j hj
      rw [Function.update_of_ne hj]
  intro q hq hother
  have hi : Γ.toVGame.expect q i (t.seq i) = a.val (t.seq i) := by
    simp only [VGame.expect, hq, pureMixed, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have ho : (∏ j ∈ Finset.univ.erase i, Γ.toVGame.expect q j (t.seq j)) =
      ∏ j ∈ Finset.univ.erase i, Γ.toVGame.expect π j (t.seq j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [VGame.expect, hother j (Finset.mem_erase.mp hj).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hi, ho, mul_assoc]

private lemma bridge (Γ : EFG) (ε : ℝ) (x : Γ.Profile) :
    (∀ i, IsEpsProperBRVert (Γ.T i).pure (Γ.uvec i x) ε (x i)) ↔
    ∃ π : ∀ i, ↥((Γ.T i).pure) → ℝ, Γ.toVGame.toNF.IsEpsProperEq ε π ∧ x = Γ.toVGame.expect π := by
  constructor
  · intro h
    unfold IsEpsProperBRVert at h
    choose w hw hsum hx hlt using h
    let π : ∀ i, ↥((Γ.T i).pure) → ℝ := fun i a => w i a.val
    have he : x = Γ.toVGame.expect π := by
      funext i
      exact (hx i).trans (Finset.sum_coe_sort (Γ.T i).pure (fun s => w i s • s)).symm
    refine ⟨π, fun i => ⟨⟨fun a => hw i a.val a.property, ?_⟩, ?_⟩, he⟩
    · exact (Finset.sum_coe_sort (Γ.T i).pure (w i)).trans (hsum i)
    · intro a b hab
      erw [bridge_dev Γ π i a, bridge_dev Γ π i b, ← he] at hab
      exact hlt i a.val a.property b.val b.property hab
  · rintro ⟨π, hπ, rfl⟩ i
    let w := fun s => if h : s ∈ (Γ.T i).pure then π i ⟨s, h⟩ else 0
    have hw (a : ↥((Γ.T i).pure)) : w a.val = π i a := dif_pos a.property
    refine ⟨w, fun s hs => (hw ⟨s, hs⟩).symm ▸ (hπ i).1.1 ⟨s, hs⟩, ?_, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort (Γ.T i).pure w]
      simp only [hw]
      exact (hπ i).1.2
    · rw [← Finset.sum_coe_sort (Γ.T i).pure (fun s => w s • s)]
      simp only [hw]
      rfl
    · intro s hs t ht hst
      rw [hw ⟨s, hs⟩, hw ⟨t, ht⟩]
      apply (hπ i).2
      erw [bridge_dev Γ π, bridge_dev Γ π]
      exact hst

private lemma limits (hbr : ∀ (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ), 0 < ε →
      (T.epsHat ε * T.nPure ≤ ε →
        ∀ x, IsEpsProperBRVert T.pure u (T.epsHat ε) x → T.IsSeqProperBR u ε x) ∧
      (ε ≤ 1 → ∀ x, T.IsSeqProperBR u (T.epsHat ε) x → IsEpsProperBRVert T.pure u ε x))
    (Γ : EFG) (x : Γ.Profile) : Γ.IsSeqProperEq x ↔ Γ.IsNFProperEqPoint x := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep (n) : 0 < e n := by unfold e; positivity
  have eu (n) : e n ≤ 1 := by
    unfold e
    exact div_le_self zero_le_one (by simp)
  have ez : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have scale (T : TFDP) (n : ℕ) : 0 < T.epsHat (e n) ∧ T.epsHat (e n) * T.nPure ≤ e n := by
    obtain ⟨s, hs, _⟩ := (best_data T 0 T.root).1
    have hn : 1 ≤ (T.nPure : ℝ) := by
      exact_mod_cast (show 1 ≤ T.nPure from Finset.card_pos.mpr ⟨s, hs⟩)
    have hm : 1 ≤ (T.m : ℝ) := by exact_mod_cast T.root.pos
    have hp := ep n
    unfold TFDP.epsHat
    constructor
    · positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), pow_succ, mul_comm _ (e n), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc
      _ ≤ 1 * (T.nPure : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le (eu n)) (by positivity)
      _ ≤ 8 * (T.nPure : ℝ) ^ 2 * T.m := by
        rw [one_mul, sq]
        exact le_trans (le_mul_of_one_le_left (by positivity) hn)
          (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 8))
            (le_mul_of_one_le_right (by positivity) hm))
  have select (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0)) :
      ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n i, d (k n) ≤ (Γ.T i).epsHat (e n) := by
    have step (n : ℕ) : ∃ m, n ≤ m ∧ ∀ i, d m ≤ (Γ.T i).epsHat (e n) := by
      apply Eventually.exists (f := atTop)
      exact (eventually_ge_atTop n).and (eventually_all.mpr fun i =>
        hd.eventually (ge_mem_nhds (scale (Γ.T i) n).1))
    choose k hk h using step
    exact ⟨k, tendsto_atTop_mono hk tendsto_id, h⟩
  have ce : Continuous Γ.toVGame.expect := by
    apply continuous_pi
    intro i
    unfold VGame.expect
    fun_prop
  constructor
  · rintro ⟨y, d, _, hd, hy, h⟩
    obtain ⟨k, hk, hsmall⟩ := select d hd
    have step (n) := (bridge Γ (e n) (y (k n))).mp (by
      intro i
      apply (hbr _ _ _ (ep n)).2 (eu n)
      obtain ⟨a,b,c⟩ := h (k n) i
      exact ⟨a,b,fun s t hst => (c s t hst).trans
        (mul_le_mul_of_nonneg_right (hsmall n i) (b t).le)⟩)
    choose p hp he using step
    have bound (n) : p n ∈ Set.Icc 0 1 := by
      refine ⟨fun i s => ((hp n i).1.1 s).le, fun i s => ?_⟩
      change p n i s ≤ 1
      exact (Finset.single_le_sum (f := p n i) (fun t _ => ((hp n i).1.1 t).le)
        (Finset.mem_univ s)).trans_eq (hp n i).1.2
    obtain ⟨q, _, f, hf, hq⟩ := isCompact_Icc.tendsto_subseq bound
    refine ⟨q, ⟨p ∘ f, e ∘ f, fun n => ep _, ez.comp hf.tendsto_atTop, hq, fun n => hp _⟩, ?_⟩
    have hx := (hy.comp hk).comp hf.tendsto_atTop
    have heq : (y ∘ k) ∘ f = Γ.toVGame.expect ∘ (p ∘ f) := funext fun n => he (f n)
    rw [heq] at hx
    exact congrFun (tendsto_nhds_unique hx (ce.continuousAt.tendsto.comp hq))
  · rintro ⟨q, ⟨p,d,_,hd,hp,h⟩,hx⟩
    obtain ⟨k, hk, hsmall⟩ := select d hd
    refine ⟨Γ.toVGame.expect ∘ (p ∘ k), e, ep, ez, ?_, ?_⟩
    · rw [show x = Γ.toVGame.expect q from funext hx]
      exact ce.continuousAt.tendsto.comp (hp.comp hk)
    intro n i
    apply (hbr _ _ _ (ep n)).1 (scale (Γ.T i) n).2
    obtain ⟨w,a,b,c,r⟩ := (bridge Γ (d (k n)) (Γ.toVGame.expect (p (k n)))).mpr
      ⟨p (k n), h (k n), rfl⟩ i
    exact ⟨w,a,b,c,fun s hs t ht hst => (r s hs t ht hst).trans
      (mul_le_mul_of_nonneg_right (hsmall n i) (a t ht).le)⟩

theorem solution :
    (∀ (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ), 0 < ε →
      (T.epsHat ε * T.nPure ≤ ε →
        ∀ x, IsEpsProperBRVert T.pure u (T.epsHat ε) x → T.IsSeqProperBR u ε x) ∧
      (ε ≤ 1 → ∀ x, T.IsSeqProperBR u (T.epsHat ε) x → IsEpsProperBRVert T.pure u ε x)) ∧
    ∀ (Γ : EFG) (x : Γ.Profile), Γ.IsSeqProperEq x ↔ Γ.IsNFProperEqPoint x := by
  have br : (∀ (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ), 0 < ε →
      (T.epsHat ε * T.nPure ≤ ε →
        ∀ x, IsEpsProperBRVert T.pure u (T.epsHat ε) x → T.IsSeqProperBR u ε x) ∧
      (ε ≤ 1 → ∀ x, T.IsSeqProperBR u (T.epsHat ε) x → IsEpsProperBRVert T.pure u ε x)) := by
    intro T u ε he
    exact ⟨forward_br T u ε he, reverse_br T u ε he⟩
  exact ⟨br, limits br⟩
