-- Prove2me | solution 1 for GenCountSampleLLL.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T14:13:39.209854+00:00
-- url     : https://prove2.me/submissions/3bc1943b-f112-4864-9659-5de1efbdea5a

import Mathlib

open scoped BigOperators

open Classical

noncomputable section

set_option maxHeartbeats 800000

/-! Auxiliary lemmas for `GenCountSampleLLL.lemma_3_3`.

The proof uses the finite product space `V → Bool` with weights
`μ ω = ∏ v, (if ω v then z v else 1 - z v)`.  For finsets `A`, `C` the event
"true on `A`, false on `C`" is measured by `lll_weight_gen`. -/

private lemma lll_weight_gen {V : Type} [Fintype V] [DecidableEq V] (z : V → ℝ) (A C : Finset V)
    (hAC : Disjoint A C) :
    ∑ ω : V → Bool, (∏ v, (if ω v then z v else 1 - z v)) *
        (∏ v, (if v ∈ A then (if ω v then (1 : ℝ) else 0)
          else if v ∈ C then (if ω v then 0 else 1) else 1))
      = (∏ v ∈ A, z v) * ∏ v ∈ C, (1 - z v) := by
  classical
  have step1 :
      ∑ ω : V → Bool, (∏ v, (if ω v then z v else 1 - z v)) *
          (∏ v, (if v ∈ A then (if ω v then (1 : ℝ) else 0)
            else if v ∈ C then (if ω v then 0 else 1) else 1))
        = ∑ ω : V → Bool, ∏ v, ((if ω v then z v else 1 - z v) *
            (if v ∈ A then (if ω v then (1 : ℝ) else 0)
              else if v ∈ C then (if ω v then 0 else 1) else 1)) := by
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [Finset.prod_mul_distrib]
  rw [step1]
  have step2 :
      ∑ ω : V → Bool, ∏ v, ((if ω v then z v else 1 - z v) *
          (if v ∈ A then (if ω v then (1 : ℝ) else 0)
            else if v ∈ C then (if ω v then 0 else 1) else 1))
        = ∏ v, ∑ b : Bool, ((if b then z v else 1 - z v) *
            (if v ∈ A then (if b then (1 : ℝ) else 0)
              else if v ∈ C then (if b then 0 else 1) else 1)) := by
    have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
      (fun v (b : Bool) => ((if b then z v else 1 - z v) *
        (if v ∈ A then (if b then (1 : ℝ) else 0)
          else if v ∈ C then (if b then 0 else 1) else 1)))
    rw [Fintype.piFinset_univ] at h
    exact h
  rw [step2]
  have step3 : ∀ v : V, (∑ b : Bool, ((if b then z v else 1 - z v) *
      (if v ∈ A then (if b then (1 : ℝ) else 0)
        else if v ∈ C then (if b then 0 else 1) else 1)))
      = (if v ∈ A then z v else if v ∈ C then 1 - z v else 1) := by
    intro v
    by_cases hvA : v ∈ A
    · simp [hvA]
    · by_cases hvC : v ∈ C
      · simp [hvA, hvC]
      · simp [hvA, hvC]
  rw [Finset.prod_congr rfl (fun v _ => step3 v)]
  have hmain : (∏ v, (if v ∈ A then z v else if v ∈ C then 1 - z v else 1))
      = (∏ v ∈ A, z v) * ∏ v ∈ C, (1 - z v) := by
    have h1 : (∏ v, (if v ∈ A then z v else if v ∈ C then 1 - z v else 1))
        = ∏ v ∈ A ∪ C, (if v ∈ A then z v else if v ∈ C then 1 - z v else 1) := by
      refine (Finset.prod_subset (Finset.subset_univ (A ∪ C)) ?_).symm
      intro x _ hx
      have hxA : x ∉ A := fun h => hx (Finset.mem_union_left _ h)
      have hxC : x ∉ C := fun h => hx (Finset.mem_union_right _ h)
      simp [hxA, hxC]
    rw [h1, Finset.prod_union hAC]
    have e1 : (∏ v ∈ A, (if v ∈ A then z v else if v ∈ C then 1 - z v else 1))
        = ∏ v ∈ A, z v :=
      Finset.prod_congr rfl (fun v hv => by simp [hv])
    have e2 : (∏ v ∈ C, (if v ∈ A then z v else if v ∈ C then 1 - z v else 1))
        = ∏ v ∈ C, (1 - z v) :=
      Finset.prod_congr rfl (fun v hv => by
        have hvA : v ∉ A := (Finset.disjoint_right.mp hAC) hv
        simp [hvA, hv])
    rw [e1, e2]
  exact hmain

private lemma lll_mask_ne_zero {V : Type} [Fintype V] [DecidableEq V] {A C : Finset V}
    (hAC : Disjoint A C) (ω : V → Bool) :
    (∏ v, (if v ∈ A then (if ω v then (1 : ℝ) else 0)
      else if v ∈ C then (if ω v then 0 else 1) else 1)) ≠ 0 ↔
      (∀ v ∈ A, ω v = true) ∧ (∀ u ∈ C, ω u = false) := by
  classical
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    constructor
    · intro v hv
      have hfac := h v (Finset.mem_univ v)
      rw [if_pos hv] at hfac
      by_cases hb : ω v = true
      · exact hb
      · have hbf : ω v = false := by cases hh : ω v <;> simp_all
        rw [hbf] at hfac
        simp at hfac
    · intro u hu
      have hfac := h u (Finset.mem_univ u)
      have huA : u ∉ A := (Finset.disjoint_right.mp hAC) hu
      rw [if_neg huA, if_pos hu] at hfac
      by_cases hb : ω u = true
      · rw [if_pos hb] at hfac
        simp at hfac
      · have hbf : ω u = false := by cases hh : ω u <;> simp_all
        exact hbf
  · intro ⟨h1, h2⟩ v _
    by_cases hvA : v ∈ A
    · rw [if_pos hvA, if_pos (h1 v hvA)]
      simp
    · rw [if_neg hvA]
      by_cases hvC : v ∈ C
      · rw [if_pos hvC]
        rw [h2 v hvC]
        simp
      · rw [if_neg hvC]
        simp

private lemma lll_mask_nonneg {V : Type} [Fintype V] [DecidableEq V] (A C : Finset V)
    (ω : V → Bool) :
    0 ≤ ∏ v, (if v ∈ A then (if ω v then (1 : ℝ) else 0)
      else if v ∈ C then (if ω v then 0 else 1) else 1) :=
  Finset.prod_nonneg (fun v _ => by split_ifs <;> norm_num)

private lemma lll_mask_le_one {V : Type} [Fintype V] [DecidableEq V] (A C : Finset V)
    (ω : V → Bool) :
    (∏ v, (if v ∈ A then (if ω v then (1 : ℝ) else 0)
      else if v ∈ C then (if ω v then 0 else 1) else 1)) ≤ 1 :=
  Finset.prod_le_one
    (fun v _ => by split_ifs <;> norm_num)
    (fun v _ => by split_ifs <;> norm_num)

/-- If `S, S'` are both connected and contain `a`, a vertex of `S \ S'` gives an edge
crossing from `S` to `S'`. -/
private lemma lll_boundary_dart {V : Type} (H : SimpleGraph V) (S S' : Finset V) (a v : V)
    (ha : a ∈ S) (ha' : a ∈ S') (hv : v ∈ S) (hv' : v ∉ S')
    (hconn : (H.induce (S : Set V)).Connected) :
    ∃ x y : V, x ∈ S ∧ x ∉ S' ∧ y ∈ S' ∧ H.Adj x y := by
  classical
  have hreach : (H.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨a, ha⟩ := hconn _ _
  obtain ⟨p⟩ := hreach
  let T : Set ↥(S : Set V) := {x | (x : V) ∈ S'}
  have hT : (⟨a, ha⟩ : ↥(S : Set V)) ∈ T := ha'
  have hnT : (⟨v, hv⟩ : ↥(S : Set V)) ∉ T := hv'
  obtain ⟨d, hd, hfst, hsnd⟩ := p.reverse.exists_boundary_dart T hT hnT
  exact ⟨(d.snd : V), (d.fst : V), d.snd.2, hsnd, hfst, d.adj.symm⟩

/-- The product comparison: internal neighbour factors are dominated by the
once-counted boundary product. -/
private lemma lll_prod_p_le {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (z : V → ℝ) (hz : ∀ v, 0 < z v ∧ z v < 1) (S : Finset V) :
    ∏ v ∈ S, (z v * ∏ u ∈ H.neighborFinset v, (1 - z u))
      ≤ (∏ v ∈ S, z v) * ∏ u ∈ S.biUnion (fun v => H.neighborFinset v) \ S, (1 - z u) := by
  classical
  have hq0 : ∀ u, 0 ≤ 1 - z u := fun u => by linarith [(hz u).2]
  have hq1 : ∀ u, 1 - z u ≤ 1 := fun u => by linarith [(hz u).1]
  have hle : ∏ v ∈ S, ∏ u ∈ H.neighborFinset v, (1 - z u)
      ≤ ∏ u ∈ S.biUnion (fun v => H.neighborFinset v), (1 - z u) := by
    induction S using Finset.induction with
    | empty => simp
    | insert v S hv ih =>
      rw [Finset.prod_insert hv, Finset.biUnion_insert]
      have hA : (0 : ℝ) ≤ ∏ u ∈ H.neighborFinset v, (1 - z u) :=
        Finset.prod_nonneg (fun u _ => hq0 u)
      calc (∏ u ∈ H.neighborFinset v, (1 - z u)) *
            ∏ w ∈ S, ∏ u ∈ H.neighborFinset w, (1 - z u)
          ≤ (∏ u ∈ H.neighborFinset v, (1 - z u)) *
              ∏ u ∈ S.biUnion (fun v => H.neighborFinset v), (1 - z u) :=
            mul_le_mul_of_nonneg_left ih hA
        _ = (∏ u ∈ H.neighborFinset v ∪ S.biUnion (fun v => H.neighborFinset v), (1 - z u)) *
              ∏ u ∈ H.neighborFinset v ∩ S.biUnion (fun v => H.neighborFinset v), (1 - z u) := by
            rw [Finset.prod_union_inter]
        _ ≤ ∏ u ∈ H.neighborFinset v ∪ S.biUnion (fun v => H.neighborFinset v), (1 - z u) := by
            refine mul_le_of_le_one_right ?_ ?_
            · exact Finset.prod_nonneg (fun u _ => hq0 u)
            · exact Finset.prod_le_one (fun u _ => hq0 u) (fun u _ => hq1 u)
  have hsplit : (∏ u ∈ S.biUnion (fun v => H.neighborFinset v) \ S, (1 - z u)) *
      (∏ u ∈ S.biUnion (fun v => H.neighborFinset v) ∩ S, (1 - z u))
      = ∏ u ∈ S.biUnion (fun v => H.neighborFinset v), (1 - z u) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hdrop : ∏ u ∈ S.biUnion (fun v => H.neighborFinset v), (1 - z u)
      ≤ ∏ u ∈ S.biUnion (fun v => H.neighborFinset v) \ S, (1 - z u) := by
    rw [← hsplit]
    exact mul_le_of_le_one_right (Finset.prod_nonneg (fun u _ => hq0 u))
      (Finset.prod_le_one (fun u _ => hq0 u) (fun u _ => hq1 u))
  calc ∏ v ∈ S, (z v * ∏ u ∈ H.neighborFinset v, (1 - z u))
      = (∏ v ∈ S, z v) * ∏ v ∈ S, ∏ u ∈ H.neighborFinset v, (1 - z u) := by
        rw [Finset.prod_mul_distrib]
    _ ≤ (∏ v ∈ S, z v) * ∏ u ∈ S.biUnion (fun v => H.neighborFinset v), (1 - z u) :=
        mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg (fun v _ => (hz v).1.le))
    _ ≤ (∏ v ∈ S, z v) * ∏ u ∈ S.biUnion (fun v => H.neighborFinset v) \ S, (1 - z u) :=
        mul_le_mul_of_nonneg_left hdrop (Finset.prod_nonneg (fun v _ => (hz v).1.le))

theorem solution {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (α : ℝ) (hα : 0 < α ∧ α < 1)
    (z w : V → ℝ) (hz : ∀ v, 0 < z v ∧ z v < 1) (hw : ∀ v, 0 ≤ w v)
    (hcond : ∀ v, w v ≤ α * z v * ∏ u ∈ H.neighborFinset v, (1 - z u)) (a : V) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => a ∈ S ∧ (H.induce (S : Set V)).Connected), ∏ v ∈ S, w v ≤ α * z a / (1 - z a) := by
  classical
  set p : V → ℝ := fun v => z v * ∏ u ∈ H.neighborFinset v, (1 - z u) with hp
  set B : Finset V → Finset V := fun S => S.biUnion (fun v => H.neighborFinset v) \ S with hB
  set μ : (V → Bool) → ℝ := fun ω => ∏ v, if ω v then z v else 1 - z v with hμ
  set mask : Finset V → (V → Bool) → ℝ := fun S ω =>
    ∏ v, (if v ∈ S then (if ω v then (1 : ℝ) else 0)
      else if v ∈ B S then (if ω v then 0 else 1) else 1) with hmask
  set F : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => a ∈ S ∧ (H.induce (S : Set V)).Connected) with hF
  have memF : ∀ S : Finset V, S ∈ F ↔ a ∈ S ∧ (H.induce (S : Set V)).Connected := by
    intro S
    rw [hF]
    simp
  have hdisjS : ∀ S : Finset V, Disjoint S (B S) := by
    intro S
    simp only [hB]
    exact Finset.disjoint_sdiff
  have mask_ne : ∀ (S : Finset V) (ω : V → Bool), mask S ω ≠ 0 ↔
      (∀ v ∈ S, ω v = true) ∧ (∀ u ∈ B S, ω u = false) := by
    intro S ω
    simpa only [hmask] using lll_mask_ne_zero (hdisjS S) ω
  have mask_nn : ∀ (S : Finset V) (ω : V → Bool), 0 ≤ mask S ω := by
    intro S ω
    simpa only [hmask] using lll_mask_nonneg S (B S) ω
  have mask_ub : ∀ (S : Finset V) (ω : V → Bool), mask S ω ≤ 1 := by
    intro S ω
    simpa only [hmask] using lll_mask_le_one S (B S) ω
  have μ_nn : ∀ ω : V → Bool, 0 ≤ μ ω := by
    intro ω
    simp only [hμ]
    refine Finset.prod_nonneg (fun v _ => ?_)
    by_cases hb : ω v = true
    · rw [if_pos hb]
      exact (hz v).1.le
    · rw [if_neg hb]
      linarith [(hz v).2]
  have hweight : ∀ S : Finset V, ∑ ω : V → Bool, μ ω * mask S ω
      = (∏ v ∈ S, z v) * ∏ u ∈ B S, (1 - z u) := by
    intro S
    simpa only [hmask, hμ] using lll_weight_gen z S (B S) (hdisjS S)
  have hwp : ∀ v : V, w v ≤ α * p v := by
    intro v
    have h := hcond v
    rw [hp]
    calc w v ≤ α * z v * ∏ u ∈ H.neighborFinset v, (1 - z u) := h
      _ = α * (z v * ∏ u ∈ H.neighborFinset v, (1 - z u)) := by ring
  have hterm : ∀ S ∈ F, ∏ v ∈ S, w v ≤ α * ∏ v ∈ S, p v := by
    intro S hS
    have haS : a ∈ S := (memF S).mp hS |>.1
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, haS⟩
    calc ∏ v ∈ S, w v ≤ ∏ v ∈ S, (α * p v) :=
          Finset.prod_le_prod (fun v _ => hw v) (fun v _ => hwp v)
      _ = α ^ S.card * ∏ v ∈ S, p v := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ α * ∏ v ∈ S, p v := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg (fun v _ => ?_))
          · exact pow_le_of_le_one hα.1.le hα.2.le (by omega)
          · rw [hp]
            exact mul_nonneg (hz v).1.le
              (Finset.prod_nonneg (fun u _ => by linarith [(hz u).2]))
  have uniq : ∀ (S S' : Finset V) (ω : V → Bool), a ∈ S → a ∈ S' →
      (H.induce (S : Set V)).Connected → (H.induce (S' : Set V)).Connected →
      mask S ω ≠ 0 → mask S' ω ≠ 0 → S = S' := by
    intro S S' ω ha ha' hc hc' hne hne'
    have key : ∀ (T T' : Finset V) (ω0 : V → Bool), a ∈ T → a ∈ T' →
        (H.induce (T : Set V)).Connected → mask T ω0 ≠ 0 → mask T' ω0 ≠ 0 →
        ∀ v ∈ T, v ∈ T' := by
      intro T T' ω0 haT haT' hcT hneT hneT' v hvT
      by_contra hvT'
      obtain ⟨x, y, hxT, hxT', hyT', hxy⟩ :=
        lll_boundary_dart H T T' a v haT haT' hvT hvT' hcT
      have hx_true : ω0 x = true := (mask_ne T ω0).mp hneT |>.1 x hxT
      have hxN : x ∈ T'.biUnion (fun v => H.neighborFinset v) := by
        refine Finset.mem_biUnion.mpr ⟨y, hyT', ?_⟩
        simpa using hxy.symm
      have hxBT' : x ∈ B T' := by
        simp only [hB]
        exact Finset.mem_sdiff.mpr ⟨hxN, hxT'⟩
      have hx_false : ω0 x = false := (mask_ne T' ω0).mp hneT' |>.2 x hxBT'
      rw [hx_true] at hx_false
      exact absurd hx_false (by simp)
    ext v
    exact ⟨key S S' ω ha ha' hc hne hne' v, key S' S ω ha' ha hc' hne' hne v⟩
  have h2 : ∑ S ∈ F, ∑ ω : V → Bool, μ ω * mask S ω
      = ∑ ω : V → Bool, μ ω * ∑ S ∈ F, mask S ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    exact (Finset.mul_sum F (fun S => mask S ω) (μ ω)).symm
  have h3 : ∀ ω : V → Bool, ∑ S ∈ F, mask S ω ≤ if ω a then (1 : ℝ) else 0 := by
    intro ω
    by_cases hω : ω a = true
    · rw [if_pos hω]
      by_cases hex : ∃ S ∈ F, mask S ω ≠ 0
      · obtain ⟨S0, hS0, hne0⟩ := hex
        have hsingle : ∑ S ∈ F, mask S ω = mask S0 ω := by
          refine Finset.sum_eq_single S0 ?_ ?_
          · intro S hS hne
            by_contra hneS
            exact hne (uniq S S0 ω ((memF S).mp hS).1 ((memF S0).mp hS0).1
              ((memF S).mp hS).2 ((memF S0).mp hS0).2 hneS hne0)
          · intro hnot
            exact absurd hS0 hnot
        rw [hsingle]
        exact mask_ub S0 ω
      · push_neg at hex
        have hz0 : ∑ S ∈ F, mask S ω = 0 :=
          Finset.sum_eq_zero (fun S hS => hex S hS)
        rw [hz0]
        exact zero_le_one
    · rw [if_neg hω]
      have hz0 : ∑ S ∈ F, mask S ω = 0 := by
        refine Finset.sum_eq_zero (fun S hS => ?_)
        have haS : a ∈ S := (memF S).mp hS |>.1
        by_contra hne
        exact hω (((mask_ne S ω).mp hne).1 a haS)
      rw [hz0]
  have h4 : ∑ ω : V → Bool, μ ω * (if ω a then (1 : ℝ) else 0) = z a := by
    have h' := lll_weight_gen z ({a} : Finset V) (∅ : Finset V) (by simp)
    have hprod : ∀ ω : V → Bool,
        (∏ v, (if v ∈ ({a} : Finset V) then (if ω v then (1 : ℝ) else 0)
          else if v ∈ (∅ : Finset V) then (if ω v then 0 else 1) else 1))
          = (if ω a then (1 : ℝ) else 0) := by
      intro ω
      rw [show (∏ v, (if v ∈ ({a} : Finset V) then (if ω v then (1 : ℝ) else 0)
            else if v ∈ (∅ : Finset V) then (if ω v then 0 else 1) else 1))
          = ∏ v, (if v ∈ ({a} : Finset V) then (if ω v then (1 : ℝ) else 0) else 1) from by
        refine Finset.prod_congr rfl (fun v _ => ?_)
        by_cases hv : v ∈ ({a} : Finset V) <;> simp [hv]]
      rw [Fintype.prod_ite_mem, Finset.prod_singleton]
    have hcongr : (∑ ω : V → Bool, μ ω * (if ω a then (1 : ℝ) else 0))
        = ∑ ω : V → Bool, μ ω * (∏ v, (if v ∈ ({a} : Finset V) then (if ω v then (1 : ℝ) else 0)
            else if v ∈ (∅ : Finset V) then (if ω v then 0 else 1) else 1)) := by
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [hprod ω]
    rw [hcongr, h']
    simp
  have hG : ∑ S ∈ F, ∏ v ∈ S, p v ≤ z a := by
    have hstep1 : ∑ S ∈ F, ∏ v ∈ S, p v
        ≤ ∑ S ∈ F, ∑ ω : V → Bool, μ ω * mask S ω := by
      refine Finset.sum_le_sum (fun S hS => ?_)
      rw [hweight S]
      simpa only [hB] using lll_prod_p_le H z hz S
    calc ∑ S ∈ F, ∏ v ∈ S, p v
        ≤ ∑ S ∈ F, ∑ ω : V → Bool, μ ω * mask S ω := hstep1
      _ = ∑ ω : V → Bool, μ ω * ∑ S ∈ F, mask S ω := h2
      _ ≤ ∑ ω : V → Bool, μ ω * (if ω a then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h3 ω) (μ_nn ω))
      _ = z a := h4
  have hsum_w : ∑ S ∈ F, ∏ v ∈ S, w v ≤ α * ∑ S ∈ F, ∏ v ∈ S, p v := by
    calc ∑ S ∈ F, ∏ v ∈ S, w v ≤ ∑ S ∈ F, α * ∏ v ∈ S, p v :=
          Finset.sum_le_sum hterm
      _ = α * ∑ S ∈ F, ∏ v ∈ S, p v :=
          (Finset.mul_sum F (fun S => ∏ v ∈ S, p v) α).symm
  calc ∑ S ∈ F, ∏ v ∈ S, w v
      ≤ α * ∑ S ∈ F, ∏ v ∈ S, p v := hsum_w
    _ ≤ α * z a := mul_le_mul_of_nonneg_left hG hα.1.le
    _ ≤ α * z a / (1 - z a) := by
        rw [le_div_iff₀ (by linarith [(hz a).2])]
        nlinarith [mul_pos hα.1 (hz a).1, mul_pos (mul_pos hα.1 (hz a).1) (hz a).1]
