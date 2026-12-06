-- Prove2me | solution 1 for FocusSetRB.theorem_1_relaxed
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:50:19.321541+00:00
-- url     : https://prove2.me/submissions/ff64af84-53b9-4ffa-b97f-8a8b5727541e

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_06.hex_58.Def_FocusSetRB_IsSetExpansionSelector
import Theorems.hex_fb.hex_f4.Thm_FocusSetRB_lemma_2
import Theorems.hex_43.hex_c6.Thm_FocusSetRB_lemma_3
import Theorems.hex_a1.hex_2e.Thm_FocusSetRB_lemma_4
import Theorems.hex_9d.hex_80.Thm_FocusSetRB_lemma_5
import Theorems.hex_db.hex_bf.Thm_FocusSetRB_lemma_11

open FocusSetRB Finset Matrix

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma rmax_nonneg [Nonempty S] (M : SingleArmMDP S) : 0 ≤ rmax M := by
  unfold rmax
  obtain ⟨s0⟩ := ‹Nonempty S›
  exact le_trans (abs_nonneg (M.r s0 false))
    (le_ciSup (f := fun p : S × Bool => |M.r p.1 p.2|) (Set.finite_range _).bddAbove (s0, false))

private lemma abs_r_le_rmax (M : SingleArmMDP S) (s : S) (a : Bool) :
    |M.r s a| ≤ rmax M := by
  unfold rmax
  exact le_ciSup (f := fun p : S × Bool => |M.r p.1 p.2|) (Set.finite_range _).bddAbove (s, a)

private lemma piBar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    0 ≤ piBar y s a := by
  unfold piBar
  split_ifs with h
  · exact div_nonneg (hy0 s a) h.le
  · norm_num

private lemma piBar_sum_one {y : S → Bool → ℝ} (s : S) :
    ∑ a : Bool, piBar y s a = 1 := by
  rw [Fintype.sum_bool]
  unfold piBar
  split_ifs with h
  · rw [← add_div, add_comm (y s true), div_self h.ne']
  · norm_num

private lemma muStar_mul_piBar {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    muStar y s * piBar y s a = y s a := by
  unfold muStar piBar
  split_ifs with h
  · field_simp [h.ne']
  · have hf : y s false = 0 := by linarith [hy0 s false, hy0 s true]
    have ht : y s true = 0 := by linarith [hy0 s false, hy0 s true]
    cases a <;> simp [hf, ht]

private lemma idealLaw_nonneg {N : ℕ} {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (Ahat : Fin N → Bool) : 0 ≤ idealLaw y x Ahat :=
  Finset.prod_nonneg fun i _ => piBar_nonneg hy0 (x i) (Ahat i)

private lemma idealLaw_sum_one {N : ℕ} (y : S → Bool → ℝ) (x : Fin N → S) :
    ∑ Ahat : Fin N → Bool, idealLaw y x Ahat = 1 := by
  unfold idealLaw
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => piBar_sum_one (x i)

private lemma idealLaw_marginal {N : ℕ} (y : S → Bool → ℝ) (x : Fin N → S)
    (i : Fin N) (g : Bool → ℝ) :
    ∑ Ahat : Fin N → Bool, idealLaw y x Ahat * g (Ahat i) =
      ∑ a : Bool, piBar y (x i) a * g a := by
  have hrewrite : ∀ Ahat : Fin N → Bool,
      idealLaw y x Ahat * g (Ahat i) =
        ∏ j : Fin N, piBar y (x j) (Ahat j) * (if j = i then g (Ahat j) else 1) := by
    intro Ahat
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp
  simp_rw [hrewrite]
  rw [← Fintype.prod_sum (fun (j : Fin N) (a : Bool) =>
    piBar y (x j) a * (if j = i then g a else 1))]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    have h := piBar_sum_one (y := y) (x j)
    rw [Fintype.sum_bool] at h
    simpa [hji] using h
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma stepProb_nonneg {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    (A : Fin N → Bool) (x' : Fin N → S) : 0 ≤ stepProb M x A x' :=
  Finset.prod_nonneg fun i _ => M.P_nonneg (x i) (A i) (x' i)

private lemma stepProb_sum_one {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    (A : Fin N → Bool) : ∑ x' : Fin N → S, stepProb M x A x' = 1 := by
  unfold stepProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => M.P_sum_one (x i) (A i)

private lemma stepProb_expect_eq_of_depends_on [Nonempty S] {N : ℕ} (M : SingleArmMDP S)
    (D' : Finset (Fin N)) (x : Fin N → S) (A₁ A₂ : Fin N → Bool)
    (hA : ∀ i ∈ D', A₁ i = A₂ i)
    (f : (Fin N → S) → ℝ)
    (hf : ∀ x₁ x₂ : Fin N → S, (∀ i ∈ D', x₁ i = x₂ i) → f x₁ = f x₂) :
    ∑ x' : Fin N → S, stepProb M x A₁ x' * f x' =
      ∑ x' : Fin N → S, stepProb M x A₂ x' * f x' := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  let e : (Fin N → S) ≃ ((i : {i : Fin N // i ∈ D'}) → S) × ((i : {i : Fin N // i ∉ D'}) → S) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin N => i ∈ D') (fun _ => S)
  have hstep_split : ∀ (A : Fin N → Bool)
      (xIn : {i : Fin N // i ∈ D'} → S) (xOut : {i : Fin N // i ∉ D'} → S),
      stepProb M x A (e.symm (xIn, xOut)) =
        (∏ i : {i : Fin N // i ∈ D'}, M.P (x i.1) (A i.1) (xIn i)) *
          (∏ i : {i : Fin N // i ∉ D'}, M.P (x i.1) (A i.1) (xOut i)) := by
    intro A xIn xOut
    unfold stepProb
    have h1 : (∏ i : {i : Fin N // i ∈ D'}, M.P (x i.1) (A i.1) (e.symm (xIn, xOut) i.1)) =
        ∏ i : {i : Fin N // i ∈ D'}, M.P (x i.1) (A i.1) (xIn i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [e, i.2]
    have h2 : (∏ i : {i : Fin N // i ∉ D'}, M.P (x i.1) (A i.1) (e.symm (xIn, xOut) i.1)) =
        ∏ i : {i : Fin N // i ∉ D'}, M.P (x i.1) (A i.1) (xOut i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [e, i.2]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin N => i ∈ D')]
    convert congrArg₂ (· * ·) h1 h2
  have hf_indep : ∀ (xIn : {i : Fin N // i ∈ D'} → S) (xOut : {i : Fin N // i ∉ D'} → S),
      f (e.symm (xIn, xOut)) = f (e.symm (xIn, fun _ => s0)) := by
    intro xIn xOut
    refine hf _ _ fun i hi => ?_
    simp [e, hi]
  have hcalc : ∀ A : Fin N → Bool,
      ∑ x' : Fin N → S, stepProb M x A x' * f x' =
        ∑ xIn : {i : Fin N // i ∈ D'} → S,
          (∏ i : {i : Fin N // i ∈ D'}, M.P (x i.1) (A i.1) (xIn i)) *
            f (e.symm (xIn, fun _ => s0)) := by
    intro A
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xIn _ => ?_
    simp_rw [hstep_split A xIn, hf_indep xIn]
    have hpull : ∑ xOut : {i : Fin N // i ∉ D'} → S,
        (∏ i : {i : Fin N // i ∈ D'}, M.P (x i.1) (A i.1) (xIn i)) *
          (∏ i : {i : Fin N // i ∉ D'}, M.P (x i.1) (A i.1) (xOut i)) *
          f (e.symm (xIn, fun _ => s0)) =
        (∏ i : {i : Fin N // i ∈ D'}, M.P (x i.1) (A i.1) (xIn i)) *
          f (e.symm (xIn, fun _ => s0)) *
          ∑ xOut : {i : Fin N // i ∉ D'} → S,
            ∏ i : {i : Fin N // i ∉ D'}, M.P (x i.1) (A i.1) (xOut i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xOut _ => by ring
    rw [hpull, ← Fintype.prod_sum]
    have hone : ∏ i : {i : Fin N // i ∉ D'}, ∑ s : S, M.P (x i.1) (A i.1) s = 1 :=
      Finset.prod_eq_one fun i _ => M.P_sum_one (x i.1) (A i.1)
    rw [hone, mul_one]
  rw [hcalc A₁, hcalc A₂]
  refine Finset.sum_congr rfl fun xIn _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hA i.1 i.2]

private lemma focusStep_nonneg {N k : ℕ} {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a)
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ} (hsel : IsSelectorKernel sel)
    {rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hrect : IsRectifier k rect) (z z' : (Fin N → S) × Finset (Fin N)) :
    0 ≤ focusStep M y sel rect z z' := by
  unfold focusStep
  exact mul_nonneg (hsel.1 z.1 z.2 z'.2)
    (Finset.sum_nonneg fun Ahat _ => mul_nonneg (idealLaw_nonneg hy0 z.1 Ahat)
      (Finset.sum_nonneg fun A _ => mul_nonneg (hrect.1 z.1 z'.2 Ahat A)
        (stepProb_nonneg M z.1 A z'.1)))

private lemma focusStep_sum_one {N k : ℕ} {M : SingleArmMDP S} {y : S → Bool → ℝ}
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ} (hsel : IsSelectorKernel sel)
    {rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hrect : IsRectifier k rect) (z : (Fin N → S) × Finset (Fin N)) :
    ∑ z' : (Fin N → S) × Finset (Fin N), focusStep M y sel rect z z' = 1 := by
  rw [Fintype.sum_prod_type_right]
  unfold focusStep
  calc ∑ D : Finset (Fin N), ∑ x' : Fin N → S,
          sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x'
      = ∑ D : Finset (Fin N), sel z.1 z.2 D *
          ∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A * ∑ x', stepProb M z.1 A x' := by
            refine Finset.sum_congr rfl fun D _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Ahat _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.mul_sum]
    _ = 1 := by
            simp_rw [stepProb_sum_one, mul_one, hrect.2.1, mul_one, idealLaw_sum_one, mul_one]
            exact hsel.2 z.1 z.2

private lemma focusLaw_nonneg {N k : ℕ} {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a)
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ} (hsel : IsSelectorKernel sel)
    {rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hrect : IsRectifier k rect) (S0 : Fin N → S) (Dinit : Finset (Fin N)) :
    ∀ t z, 0 ≤ focusLaw M y sel rect S0 Dinit t z
  | 0, z => by dsimp [focusLaw]; split_ifs <;> norm_num
  | t + 1, z' => Finset.sum_nonneg fun z _ =>
      mul_nonneg (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z) (focusStep_nonneg hy0 hsel hrect z z')

private lemma focusLaw_sum_one {N k : ℕ} {M : SingleArmMDP S} {y : S → Bool → ℝ}
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ} (hsel : IsSelectorKernel sel)
    {rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hrect : IsRectifier k rect) (S0 : Fin N → S) (Dinit : Finset (Fin N)) :
    ∀ t, ∑ z, focusLaw M y sel rect S0 Dinit t z = 1
  | 0 => by simp [focusLaw]
  | t + 1 => by
      dsimp [focusLaw]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, focusStep_sum_one hsel hrect, mul_one]
      exact focusLaw_sum_one hsel hrect S0 Dinit t

private lemma charged_step {N k : ℕ} {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a)
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ} (hsel : IsSelectorKernel sel)
    {rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hrect : IsRectifier k rect) (S0 : Fin N → S) (Dinit : Finset (Fin N))
    {x : Fin N → S} {D : Finset (Fin N)}
    (hc : IsChargedPair M y sel rect S0 Dinit x D)
    {Ahat A : Fin N → Bool} {x' : Fin N → S} {D' : Finset (Fin N)}
    (hAhat : 0 < idealLaw y x Ahat) (hA : 0 < rect x D Ahat A)
    (hx' : 0 < stepProb M x A x') (hD' : 0 < sel x' D D') :
    IsChargedPair M y sel rect S0 Dinit x' D' := by
  obtain ⟨t, Dprev, hpos⟩ := hc
  have hlaw_nn := focusLaw_nonneg (M := M) hy0 hsel hrect S0 Dinit t (x, Dprev)
  have hsel_nn := hsel.1 x Dprev D
  have hlaw_pos : 0 < focusLaw M y sel rect S0 Dinit t (x, Dprev) := by
    by_contra hle; push Not at hle
    have h0 : focusLaw M y sel rect S0 Dinit t (x, Dprev) = 0 := le_antisymm hle hlaw_nn
    rw [h0, zero_mul] at hpos; linarith
  have hsel_pos : 0 < sel x Dprev D := by
    by_contra hle; push Not at hle
    have h0 : sel x Dprev D = 0 := le_antisymm hle hsel_nn
    rw [h0, mul_zero] at hpos; linarith
  have hstep_pos : 0 < focusStep M y sel rect (x, Dprev) (x', D) := by
    unfold focusStep
    refine mul_pos hsel_pos ?_
    have hinner : 0 < idealLaw y x Ahat * (rect x D Ahat A * stepProb M x A x') :=
      mul_pos hAhat (mul_pos hA hx')
    have hle1 : rect x D Ahat A * stepProb M x A x' ≤
        ∑ A0, rect x D Ahat A0 * stepProb M x A0 x' :=
      Finset.single_le_sum (fun A0 _ => mul_nonneg (hrect.1 x D Ahat A0) (stepProb_nonneg M x A0 x'))
        (Finset.mem_univ A)
    have hle2 : idealLaw y x Ahat * (rect x D Ahat A * stepProb M x A x') ≤
        ∑ Ahat0, idealLaw y x Ahat0 * ∑ A0, rect x D Ahat0 A0 * stepProb M x A0 x' :=
      le_trans (mul_le_mul_of_nonneg_left hle1 hAhat.le)
        (Finset.single_le_sum (fun Ahat0 _ => mul_nonneg (idealLaw_nonneg hy0 x Ahat0)
          (Finset.sum_nonneg fun A0 _ => mul_nonneg (hrect.1 x D Ahat0 A0) (stepProb_nonneg M x A0 x')))
          (Finset.mem_univ Ahat))
    linarith
  have hnext_pos : 0 < focusLaw M y sel rect S0 Dinit (t + 1) (x', D) := by
    dsimp [focusLaw]
    have hle : focusLaw M y sel rect S0 Dinit t (x, Dprev) *
        focusStep M y sel rect (x, Dprev) (x', D) ≤
        ∑ z, focusLaw M y sel rect S0 Dinit t z * focusStep M y sel rect z (x', D) :=
      Finset.single_le_sum (fun z _ => mul_nonneg (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z)
        (focusStep_nonneg hy0 hsel hrect z (x', D))) (Finset.mem_univ (x, Dprev))
    exact lt_of_lt_of_le (mul_pos hlaw_pos hstep_pos) hle
  exact ⟨t + 1, D, mul_pos hnext_pos hD'⟩

private lemma Rrel_eq_lpObjective {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hy : IsLPOptimal M α y) : Rrel M α = lpObjective M y := by
  unfold Rrel
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨lpObjective M y, y, hy.1, rfl⟩ ?_
    rintro v ⟨y', hy'F, rfl⟩
    exact hy.2 y' hy'F
  · refine le_csSup ?_ ⟨y, hy.1, rfl⟩
    refine ⟨lpObjective M y, ?_⟩
    rintro v ⟨y', hy'F, rfl⟩
    exact hy.2 y' hy'F

private lemma frac_le_one {N : ℕ} (hN : 1 ≤ N) (D : Finset (Fin N)) : frac D ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  unfold frac
  rw [div_le_one hNpos]
  have hle : D.card ≤ N := by
    simpa [Fintype.card_fin] using Finset.card_le_univ D
  exact_mod_cast hle

private lemma frac_univ {N : ℕ} (hN : 1 ≤ N) : frac (Finset.univ : Finset (Fin N)) = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  unfold frac
  simp [Fintype.card_fin, hNpos.ne']

private lemma frac_sdiff {N : ℕ} {D' D : Finset (Fin N)} (hsub : D' ⊆ D) :
    frac (D \ D') = frac D - frac D' := by
  unfold frac
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div]

private lemma sum_ideal_reward {N : ℕ} (M : SingleArmMDP S) (y : S → Bool → ℝ) (x : Fin N → S) :
    ∑ Ahat : Fin N → Bool, idealLaw y x Ahat * ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i)) =
      ∑ s : S, scaledCount x Finset.univ s * ∑ a : Bool, piBar y s a * M.r s a := by
  calc ∑ Ahat : Fin N → Bool, idealLaw y x Ahat * ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i))
      = ∑ Ahat : Fin N → Bool, ∑ i : Fin N, (1 / (N : ℝ)) * (idealLaw y x Ahat * M.r (x i) (Ahat i)) := by
          refine Finset.sum_congr rfl fun Ahat _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ Ahat : Fin N → Bool, idealLaw y x Ahat * M.r (x i) (Ahat i) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ a : Bool, piBar y (x i) a * M.r (x i) a := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => idealLaw_marginal y x i (fun a => M.r (x i) a)
    _ = (1 / (N : ℝ)) * ∑ s : S, ∑ i ∈ Finset.univ.filter (fun i : Fin N => x i = s),
          ∑ a : Bool, piBar y s a * M.r s a := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := x) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ s : S, scaledCount x Finset.univ s * ∑ a : Bool, piBar y s a * M.r s a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul, scaledCount]
          ring

private lemma abs_focusReward_le_rmax [Nonempty S] {N k : ℕ} (hN : 1 ≤ N)
    {M : SingleArmMDP S} {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    {sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ} (hsel : IsSelectorKernel sel)
    {rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ}
    (hrect : IsRectifier k rect) (S0 : Fin N → S) (Dinit : Finset (Fin N)) (t : ℕ) :
    |focusReward M y sel rect S0 Dinit t| ≤ rmax M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hr_bd : ∀ (x : Fin N → S) (A : Fin N → Bool),
      |(1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (A i)| ≤ rmax M := by
    intro x A
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
    calc (1 / (N : ℝ)) * |∑ i : Fin N, M.r (x i) (A i)|
        ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |M.r (x i) (A i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, rmax M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => abs_r_le_rmax M (x i) (A i))
            (by positivity)
      _ = rmax M := by simp [hNpos.ne']
  unfold focusReward
  calc |∑ z, focusLaw M y sel rect S0 Dinit t z *
          ∑ D, sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
            ∑ A, rect z.1 D Ahat A * ((1 / (N : ℝ)) * ∑ i, M.r (z.1 i) (A i))|
      ≤ ∑ z, focusLaw M y sel rect S0 Dinit t z *
          ∑ D, sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
            ∑ A, rect z.1 D Ahat A * rmax M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_of_nonneg (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z)]
        refine mul_le_mul_of_nonneg_left ?_ (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D _ => ?_)
        rw [abs_mul, abs_of_nonneg (hsel.1 z.1 z.2 D)]
        refine mul_le_mul_of_nonneg_left ?_ (hsel.1 z.1 z.2 D)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Ahat _ => ?_)
        rw [abs_mul, abs_of_nonneg (idealLaw_nonneg hy0 z.1 Ahat)]
        refine mul_le_mul_of_nonneg_left ?_ (idealLaw_nonneg hy0 z.1 Ahat)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
        rw [abs_mul, abs_of_nonneg (hrect.1 z.1 D Ahat A)]
        exact mul_le_mul_of_nonneg_left (hr_bd z.1 A) (hrect.1 z.1 D Ahat A)
    _ = rmax M := by
        have h1 : ∀ (x : Fin N → S) (D : Finset (Fin N)) (Ahat : Fin N → Bool),
            ∑ A, rect x D Ahat A * rmax M = rmax M := fun x D Ahat => by
          rw [← Finset.sum_mul, hrect.2.1, one_mul]
        have h2 : ∀ (x : Fin N → S), ∑ Ahat, idealLaw y x Ahat * rmax M = rmax M := fun x => by
          rw [← Finset.sum_mul, idealLaw_sum_one, one_mul]
        have h3 : ∀ (x : Fin N → S) (Dprev : Finset (Fin N)),
            ∑ D, sel x Dprev D * rmax M = rmax M := fun x Dprev => by
          rw [← Finset.sum_mul, hsel.2, one_mul]
        simp_rw [h1, h2, h3]
        rw [← Finset.sum_mul, focusLaw_sum_one (M := M) hsel hrect, one_mul]

private lemma meta_theorem_Rrel {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ}
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y)
    {N k : ℕ} (hN : 1 ≤ N) (S0 : Fin N → S) (Dinit : Finset (Fin N))
    (sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ) (hsel : IsSelectorKernel sel)
    (rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hrect : IsRectifier k rect)
    (𝒟 : Set (Finset (Fin N))) (h : (Fin N → S) → Finset (Fin N) → ℝ)
    (ρ₂ Kdrift Kdist Lh Kconf Kmono Lcov Kcov : ℝ)
    (hLyap : IsSubsetLyapunov M y 𝒟 h ρ₂ Kdrift Kdist Lh)
    (huniv : (Finset.univ : Finset (Fin N)) ∈ 𝒟)
    (hKconf : 0 < Kconf) (hKmono : 0 < Kmono) (hLcov : 0 < Lcov) (hKcov : 0 < Kcov)
    (hmem : ∀ x D, IsChargedPair M y sel rect S0 Dinit x D → D ∈ 𝒟)
    (hC1 : ∀ x D, IsChargedPair M y sel rect S0 Dinit x D →
      ∃ Dsub : (Fin N → Bool) → (Fin N → Bool) → Finset (Fin N),
        (∀ Ahat A, 0 < idealLaw y x Ahat → 0 < rect x D Ahat A →
          Dsub Ahat A ⊆ D ∧ Dsub Ahat A ∈ 𝒟 ∧ ∀ i ∈ Dsub Ahat A, A i = Ahat i) ∧
        ∑ Ahat, idealLaw y x Ahat *
            ∑ A, rect x D Ahat A * frac (D \ Dsub Ahat A) ≤
          Kconf / Real.sqrt N)
    (hC2 : ∀ x D, IsChargedPair M y sel rect S0 Dinit x D →
      (∀ Ahat A x' D', 0 < idealLaw y x Ahat → 0 < rect x D Ahat A → 0 < stepProb M x A x' →
          0 < sel x' D D' → D ⊆ D' ∨ D' ⊆ D) ∧
      ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0 ≤
        Kmono / Real.sqrt N)
    (hC3 : ∀ x D, IsChargedPair M y sel rect S0 Dinit x D →
      1 - frac D ≤ Lcov * h x D + Kcov / Real.sqrt N) :
    Rrel M α - focusRminus M y sel rect S0 Dinit ≤
      rmax M * ((1 / Kdist + 2 / Lh) *
          ((Kdrift + 2 * Lh * Kconf + 2 * Lh * Kmono +
              (1 - ρ₂) * Lh * Kcov / (1 + Lh * Lcov)) /
            (1 - (1 - (1 - ρ₂) / (1 + Lh * Lcov)))) + 2 * Kconf) * (1 / Real.sqrt N) := by
  have hy0 : ∀ s a, 0 ≤ y s a := hy.1.2.2.2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  obtain ⟨hdep, ⟨hρ₂_pos, hρ₂_lt1, hKdrift_pos, hdrift⟩, ⟨hKdist_pos, hdist⟩, ⟨hLh_pos, hLip⟩⟩ := hLyap
  have hrmax_nn : 0 ≤ rmax M := rmax_nonneg M
  let V : (Fin N → S) → Finset (Fin N) → ℝ := fun x D => h x D + Lh * (1 - frac D)
  let EV : ℕ → ℝ := fun t =>
    ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) * V z.1 D
  let denom : ℝ := 1 + Lh * Lcov
  have hdenom_pos : 0 < denom := by positivity
  let ρ₁ : ℝ := 1 - (1 - ρ₂) / denom
  let K₁ : ℝ := Kdrift + 2 * Lh * Kconf + 2 * Lh * Kmono + (1 - ρ₂) * Lh * Kcov / denom
  have h1mρ₁_pos : 0 < 1 - ρ₁ := by
    have : 1 - ρ₁ = (1 - ρ₂) / denom := by ring
    rw [this]
    exact div_pos (by linarith) hdenom_pos
  have hV_nn : ∀ x D, D ∈ 𝒟 → 0 ≤ V x D := by
    intro x D hDmem
    have hl1_nn : 0 ≤ l1Dev y x D := Finset.sum_nonneg fun s _ => abs_nonneg _
    have hh_nn : 0 ≤ h x D := le_trans (mul_nonneg hKdist_pos.le hl1_nn) (hdist D hDmem x)
    have hf_le : frac D ≤ 1 := frac_le_one hN D
    dsimp only [V]
    nlinarith
  have hEV_nn : ∀ t, 0 ≤ EV t := by
    intro t
    refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun D _ => ?_
    have hnn : 0 ≤ focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D :=
      mul_nonneg (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z) (hsel.1 z.1 z.2 D)
    by_cases hpos : 0 < focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D
    · exact mul_nonneg hpos.le (hV_nn z.1 D (hmem z.1 D ⟨t, z.2, hpos⟩))
    · have h0 : focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D = 0 :=
        le_antisymm (not_lt.mp hpos) hnn
      rw [h0, zero_mul]
  -- Step 1: Per-pair reward gap bound
  have hpair_gap : ∀ x D, IsChargedPair M y sel rect S0 Dinit x D →
      lpObjective M y -
        (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (A i))) ≤
        rmax M * (1 / Kdist + 2 / Lh) * V x D + 2 * rmax M * Kconf / Real.sqrt N := by
    intro x D hc
    have hDmem : D ∈ 𝒟 := hmem x D hc
    obtain ⟨Dsub, hDsub_props, hDsub_exp⟩ := hC1 x D hc
    -- 1a. Difference between ideal actions and rectified actions
    have hact_diff :
        (∑ Ahat, idealLaw y x Ahat * ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i))) -
          (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (A i))) ≤
          2 * rmax M * (1 - frac D) + 2 * rmax M * (Kconf / Real.sqrt N) := by
      have hrew :
          (∑ Ahat, idealLaw y x Ahat * ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i))) -
            (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (A i))) =
          ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ((1 / (N : ℝ)) * ∑ i : Fin N, (M.r (x i) (Ahat i) - M.r (x i) (A i))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun Ahat _ => ?_
        rw [← mul_sub]
        congr 1
        have h1 : (1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i) =
            ∑ A, rect x D Ahat A * ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i)) := by
          rw [← Finset.sum_mul, hrect.2.1 x D Ahat, one_mul]
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hrew]
      have hpt : ∀ Ahat A,
          idealLaw y x Ahat * (rect x D Ahat A *
            ((1 / (N : ℝ)) * ∑ i : Fin N, (M.r (x i) (Ahat i) - M.r (x i) (A i)))) ≤
          idealLaw y x Ahat * (rect x D Ahat A *
            (2 * rmax M * ((1 - frac D) + frac (D \ Dsub Ahat A)))) := by
        intro Ahat A
        by_cases hAhat : 0 < idealLaw y x Ahat
        · by_cases hA : 0 < rect x D Ahat A
          · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA.le) hAhat.le
            obtain ⟨hsub, _, hagree⟩ := hDsub_props Ahat A hAhat hA
            have hsum_le : ∑ i : Fin N, (M.r (x i) (Ahat i) - M.r (x i) (A i)) ≤
                ∑ i : Fin N, if i ∈ Dsub Ahat A then (0 : ℝ) else 2 * rmax M := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs with hi
              · rw [hagree i hi, sub_self]
              · have h1 := (le_abs_self _).trans (abs_r_le_rmax M (x i) (Ahat i))
                have h2 := (neg_le_abs _).trans (abs_r_le_rmax M (x i) (A i))
                linarith
            have hcard : ∑ i : Fin N, (if i ∈ Dsub Ahat A then (0 : ℝ) else 2 * rmax M) =
                2 * rmax M * ((N : ℝ) - ((Dsub Ahat A).card : ℝ)) := by
              have hrewrite : ∑ i : Fin N, (if i ∈ Dsub Ahat A then (0 : ℝ) else 2 * rmax M) =
                  ∑ i ∈ Finset.univ \ Dsub Ahat A, (2 * rmax M) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
                congr 1
                ext i
                simp
              rw [hrewrite, Finset.sum_const, nsmul_eq_mul,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by simpa [Fintype.card_fin] using Finset.card_le_univ (Dsub Ahat A))]
              ring
            calc (1 / (N : ℝ)) * ∑ i : Fin N, (M.r (x i) (Ahat i) - M.r (x i) (A i))
                ≤ (1 / (N : ℝ)) * (2 * rmax M * ((N : ℝ) - ((Dsub Ahat A).card : ℝ))) := by
                  rw [← hcard]
                  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = 2 * rmax M * (1 - frac (Dsub Ahat A)) := by
                  unfold frac
                  field_simp [hNpos.ne']
              _ = 2 * rmax M * ((1 - frac D) + frac (D \ Dsub Ahat A)) := by
                  rw [frac_sdiff hsub]
                  ring
          · have hA0 : rect x D Ahat A = 0 := le_antisymm (not_lt.mp hA) (hrect.1 x D Ahat A)
            simp [hA0]
        · have hAhat0 : idealLaw y x Ahat = 0 :=
            le_antisymm (not_lt.mp hAhat) (idealLaw_nonneg hy0 x Ahat)
          simp [hAhat0]
      calc ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ((1 / (N : ℝ)) * ∑ i : Fin N, (M.r (x i) (Ahat i) - M.r (x i) (A i)))
          ≤ ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              (2 * rmax M * ((1 - frac D) + frac (D \ Dsub Ahat A))) := by
            refine Finset.sum_le_sum fun Ahat _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum fun A _ => hpt Ahat A
        _ = 2 * rmax M * (1 - frac D) +
            2 * rmax M * (∑ Ahat, idealLaw y x Ahat *
              ∑ A, rect x D Ahat A * frac (D \ Dsub Ahat A)) := by
            have h1 : ∀ Ahat,
                ∑ A, rect x D Ahat A * (2 * rmax M * ((1 - frac D) + frac (D \ Dsub Ahat A))) =
                  2 * rmax M * (1 - frac D) +
                    2 * rmax M * ∑ A, rect x D Ahat A * frac (D \ Dsub Ahat A) := by
              intro Ahat
              have hexp : ∀ A,
                  rect x D Ahat A * (2 * rmax M * ((1 - frac D) + frac (D \ Dsub Ahat A))) =
                    rect x D Ahat A * (2 * rmax M * (1 - frac D)) +
                      2 * rmax M * (rect x D Ahat A * frac (D \ Dsub Ahat A)) := fun A => by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hrect.2.1 x D Ahat,
                one_mul, ← Finset.mul_sum]
            simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, idealLaw_sum_one,
              one_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Ahat _ => by ring
        _ ≤ 2 * rmax M * (1 - frac D) + 2 * rmax M * (Kconf / Real.sqrt N) := by
            linarith [mul_le_mul_of_nonneg_left hDsub_exp (by positivity : 0 ≤ 2 * rmax M)]
    -- 1b. Difference between LP objective and ideal reward
    have hideal_diff :
        lpObjective M y -
          (∑ Ahat, idealLaw y x Ahat * ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (Ahat i))) ≤
          rmax M * l1Dev y x Finset.univ := by
      rw [sum_ideal_reward]
      have hlp : lpObjective M y = ∑ s : S, muStar y s * ∑ a : Bool, piBar y s a * M.r s a := by
        unfold lpObjective
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, muStar_mul_piBar hy0 s a, mul_comm]
      rw [hlp, ← Finset.sum_sub_distrib]
      unfold l1Dev
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← sub_mul, frac_univ hN, one_mul]
      have hpi_bd : |∑ a : Bool, piBar y s a * M.r s a| ≤ rmax M := by
        calc |∑ a : Bool, piBar y s a * M.r s a|
            ≤ ∑ a : Bool, |piBar y s a * M.r s a| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Bool, piBar y s a * rmax M := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_of_nonneg (piBar_nonneg hy0 s a)]
              exact mul_le_mul_of_nonneg_left (abs_r_le_rmax M s a) (piBar_nonneg hy0 s a)
          _ = rmax M := by rw [← Finset.sum_mul, piBar_sum_one, one_mul]
      calc (muStar y s - scaledCount x Finset.univ s) * ∑ a : Bool, piBar y s a * M.r s a
          ≤ |(muStar y s - scaledCount x Finset.univ s) * ∑ a : Bool, piBar y s a * M.r s a| :=
            le_abs_self _
        _ = |scaledCount x Finset.univ s - muStar y s| * |∑ a : Bool, piBar y s a * M.r s a| := by
            rw [abs_mul, abs_sub_comm]
        _ ≤ |scaledCount x Finset.univ s - muStar y s| * rmax M :=
            mul_le_mul_of_nonneg_left hpi_bd (abs_nonneg _)
        _ = rmax M * |scaledCount x Finset.univ s - muStar y s| := mul_comm _ _
    -- 1c. Bound l1Dev and (1 - frac D) by V x D
    have hl1_le_V : l1Dev y x Finset.univ ≤ (1 / Kdist) * V x D := by
      have h1 := hdist Finset.univ huniv x
      have h2 := hLip D hDmem Finset.univ huniv (Finset.subset_univ D) x
      have h3 : h x Finset.univ - h x D ≤ Lh * (1 - frac D) := by
        rw [frac_univ hN] at h2
        exact (le_abs_self _).trans h2
      have h4 : Kdist * l1Dev y x Finset.univ ≤ V x D := by
        dsimp only [V]
        linarith
      have hdiv := div_le_div_of_nonneg_right h4 hKdist_pos.le
      have hLHS : Kdist * l1Dev y x Finset.univ / Kdist = l1Dev y x Finset.univ := by
        field_simp [hKdist_pos.ne']
      rw [hLHS] at hdiv
      simpa [one_div, div_eq_inv_mul] using hdiv
    have hcomp_le_V : 1 - frac D ≤ (1 / Lh) * V x D := by
      have hl1_nn : 0 ≤ l1Dev y x D := Finset.sum_nonneg fun s _ => abs_nonneg _
      have hh_nn : 0 ≤ h x D := le_trans (mul_nonneg hKdist_pos.le hl1_nn) (hdist D hDmem x)
      have h1 : Lh * (1 - frac D) ≤ V x D := by
        dsimp only [V]
        linarith
      have hdiv := div_le_div_of_nonneg_right h1 hLh_pos.le
      have hLHS : Lh * (1 - frac D) / Lh = 1 - frac D := by
        field_simp [hLh_pos.ne']
      rw [hLHS] at hdiv
      simpa [one_div, div_eq_inv_mul] using hdiv
    have hrmax_l1 : rmax M * l1Dev y x Finset.univ ≤ rmax M * ((1 / Kdist) * V x D) :=
      mul_le_mul_of_nonneg_left hl1_le_V hrmax_nn
    have hrmax_comp : 2 * rmax M * (1 - frac D) ≤ 2 * rmax M * ((1 / Lh) * V x D) :=
      mul_le_mul_of_nonneg_left hcomp_le_V (by positivity)
    have hsum_comb :
        lpObjective M y -
          (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ((1 / (N : ℝ)) * ∑ i : Fin N, M.r (x i) (A i))) ≤
        rmax M * ((1 / Kdist) * V x D) + 2 * rmax M * ((1 / Lh) * V x D) +
          2 * rmax M * (Kconf / Real.sqrt N) := by linarith
    have halg :
        rmax M * ((1 / Kdist) * V x D) + 2 * rmax M * ((1 / Lh) * V x D) +
          2 * rmax M * (Kconf / Real.sqrt N) =
        rmax M * (1 / Kdist + 2 / Lh) * V x D + 2 * rmax M * Kconf / Real.sqrt N := by ring
    linarith
  -- Step 2: Per-step reward gap bound (summing hpair_gap over (z, D))
  have hstep_gap : ∀ t,
      lpObjective M y - focusReward M y sel rect S0 Dinit t ≤
        rmax M * (1 / Kdist + 2 / Lh) * EV t + 2 * rmax M * Kconf / Real.sqrt N := by
    intro t
    have hweight_sum : ∑ z, ∑ D, focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D = 1 := by
      simp_rw [← Finset.mul_sum, hsel.2, mul_one]
      exact focusLaw_sum_one hsel hrect S0 Dinit t
    have hlp_rew : lpObjective M y =
        ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) * lpObjective M y := by
      simp_rw [← Finset.sum_mul]
      rw [hweight_sum, one_mul]
    have hrew_rew : focusReward M y sel rect S0 Dinit t =
        ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
          (∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
            ((1 / (N : ℝ)) * ∑ i, M.r (z.1 i) (A i))) := by
      unfold focusReward
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    have hdiff : lpObjective M y - focusReward M y sel rect S0 Dinit t =
        ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
          (lpObjective M y - ∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
            ((1 / (N : ℝ)) * ∑ i, M.r (z.1 i) (A i))) := by
      conv_lhs => rw [hlp_rew, hrew_rew]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun D _ => by ring
    rw [hdiff]
    calc ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
            (lpObjective M y - ∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
              ((1 / (N : ℝ)) * ∑ i, M.r (z.1 i) (A i)))
        ≤ ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
            (rmax M * (1 / Kdist + 2 / Lh) * V z.1 D + 2 * rmax M * Kconf / Real.sqrt N) := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun D _ => ?_
          have hnn : 0 ≤ focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D :=
            mul_nonneg (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z) (hsel.1 z.1 z.2 D)
          by_cases hpos : 0 < focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D
          · exact mul_le_mul_of_nonneg_left (hpair_gap z.1 D ⟨t, z.2, hpos⟩) hpos.le
          · have h0 : focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D = 0 :=
              le_antisymm (not_lt.mp hpos) hnn
            simp [h0]
      _ = rmax M * (1 / Kdist + 2 / Lh) * EV t + 2 * rmax M * Kconf / Real.sqrt N := by
          have hexp : ∀ z D,
              (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
                (rmax M * (1 / Kdist + 2 / Lh) * V z.1 D + 2 * rmax M * Kconf / Real.sqrt N) =
              rmax M * (1 / Kdist + 2 / Lh) *
                ((focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) * V z.1 D) +
              (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
                (2 * rmax M * Kconf / Real.sqrt N) := fun z D => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          simp_rw [← Finset.sum_mul]
          rw [hweight_sum, one_mul]
  -- Step 3: Per-pair Lyapunov drift bound
  have hpair_drift : ∀ x D, IsChargedPair M y sel rect S0 Dinit x D →
      ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * V x' D' ≤
        ρ₁ * V x D + K₁ / Real.sqrt N := by
    intro x D hc
    have hDmem : D ∈ 𝒟 := hmem x D hc
    obtain ⟨Dsub, hDsub_props, hDsub_exp⟩ := hC1 x D hc
    obtain ⟨hC2_mono, hC2_exp⟩ := hC2 x D hc
    have hC3_cov := hC3 x D hc
    -- 3a. Bound expected h(X_{t+1}, D)
    have hh_drift :
        ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ∑ x', stepProb M x A x' * h x' D ≤
          ρ₂ * h x D + (Kdrift + 2 * Lh * Kconf) / Real.sqrt N := by
      have hinner : ∀ Ahat A,
          idealLaw y x Ahat * (rect x D Ahat A * ∑ x', stepProb M x A x' * h x' D) ≤
          idealLaw y x Ahat * (rect x D Ahat A *
            ((∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
              2 * Lh * frac (D \ Dsub Ahat A))) := by
        intro Ahat A
        by_cases hAhat : 0 < idealLaw y x Ahat
        · by_cases hA : 0 < rect x D Ahat A
          · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA.le) hAhat.le
            obtain ⟨hsub, hDsub_mem, hagree⟩ := hDsub_props Ahat A hAhat hA
            have h1 : ∑ x', stepProb M x A x' * h x' D ≤
                (∑ x', stepProb M x A x' * h x' (Dsub Ahat A)) + Lh * frac (D \ Dsub Ahat A) := by
              have hpt : ∀ x', stepProb M x A x' * h x' D ≤
                  stepProb M x A x' * (h x' (Dsub Ahat A) + Lh * frac (D \ Dsub Ahat A)) := by
                intro x'
                refine mul_le_mul_of_nonneg_left ?_ (stepProb_nonneg M x A x')
                have hlip := hLip (Dsub Ahat A) hDsub_mem D hDmem hsub x'
                rw [← frac_sdiff hsub] at hlip
                linarith [(le_abs_self _).trans hlip]
              calc ∑ x', stepProb M x A x' * h x' D
                  ≤ ∑ x', stepProb M x A x' * (h x' (Dsub Ahat A) + Lh * frac (D \ Dsub Ahat A)) :=
                    Finset.sum_le_sum fun x' _ => hpt x'
                _ = (∑ x', stepProb M x A x' * h x' (Dsub Ahat A)) + Lh * frac (D \ Dsub Ahat A) := by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stepProb_sum_one,
                      one_mul]
            have h2 : ∑ x', stepProb M x A x' * h x' (Dsub Ahat A) =
                ∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' (Dsub Ahat A) := by
              refine stepProb_expect_eq_of_depends_on M (Dsub Ahat A) x A
                (followOn D Ahat (fun _ => false)) ?_ (fun x' => h x' (Dsub Ahat A)) ?_
              · intro i hi
                simp [followOn, hsub hi, hagree i hi]
              · intro x₁ x₂ hx
                exact hdep (Dsub Ahat A) hDsub_mem x₁ x₂ hx
            have h3 : ∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' (Dsub Ahat A) ≤
                (∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                  Lh * frac (D \ Dsub Ahat A) := by
              have hpt : ∀ x',
                  stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' (Dsub Ahat A) ≤
                  stepProb M x (followOn D Ahat (fun _ => false)) x' *
                    (h x' D + Lh * frac (D \ Dsub Ahat A)) := by
                intro x'
                refine mul_le_mul_of_nonneg_left ?_ (stepProb_nonneg M x _ x')
                have hlip := hLip (Dsub Ahat A) hDsub_mem D hDmem hsub x'
                rw [← frac_sdiff hsub] at hlip
                linarith [(neg_le_abs _).trans hlip]
              calc ∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' (Dsub Ahat A)
                  ≤ ∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' *
                      (h x' D + Lh * frac (D \ Dsub Ahat A)) :=
                    Finset.sum_le_sum fun x' _ => hpt x'
                _ = (∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                      Lh * frac (D \ Dsub Ahat A) := by
                    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stepProb_sum_one,
                      one_mul]
            linarith
          · have hA0 : rect x D Ahat A = 0 := le_antisymm (not_lt.mp hA) (hrect.1 x D Ahat A)
            simp [hA0]
        · have hAhat0 : idealLaw y x Ahat = 0 :=
            le_antisymm (not_lt.mp hAhat) (idealLaw_nonneg hy0 x Ahat)
          simp [hAhat0]
      calc ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' * h x' D
          ≤ ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ((∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                2 * Lh * frac (D \ Dsub Ahat A)) := by
            refine Finset.sum_le_sum fun Ahat _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum fun A _ => hinner Ahat A
        _ = (∑ Ahat, idealLaw y x Ahat *
              ∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
            2 * Lh * (∑ Ahat, idealLaw y x Ahat *
              ∑ A, rect x D Ahat A * frac (D \ Dsub Ahat A)) := by
            have h1 : ∀ Ahat,
                ∑ A, rect x D Ahat A *
                  ((∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                    2 * Lh * frac (D \ Dsub Ahat A)) =
                (∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                  2 * Lh * ∑ A, rect x D Ahat A * frac (D \ Dsub Ahat A) := by
              intro Ahat
              have hexp : ∀ A,
                  rect x D Ahat A *
                    ((∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                      2 * Lh * frac (D \ Dsub Ahat A)) =
                  rect x D Ahat A *
                    (∑ x', stepProb M x (followOn D Ahat (fun _ => false)) x' * h x' D) +
                    2 * Lh * (rect x D Ahat A * frac (D \ Dsub Ahat A)) := fun A => by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hrect.2.1 x D Ahat,
                one_mul, ← Finset.mul_sum]
            simp_rw [h1, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Ahat _ => by ring
        _ ≤ (ρ₂ * h x D + Kdrift / Real.sqrt N) + 2 * Lh * (Kconf / Real.sqrt N) := by
            have hd := hdrift D hDmem x (fun _ => false)
            have hc1 := mul_le_mul_of_nonneg_left hDsub_exp (by positivity : 0 ≤ 2 * Lh)
            linarith
        _ = ρ₂ * h x D + (Kdrift + 2 * Lh * Kconf) / Real.sqrt N := by ring
    -- 3b. Pointwise bound on V x' D' via Lipschitz + monotonicity
    have hV_step :
        ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * V x' D' ≤
          (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ∑ x', stepProb M x A x' * h x' D) +
            Lh * (1 - frac D) +
            2 * Lh * (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0) := by
      have hpt : ∀ Ahat A x' D',
          idealLaw y x Ahat * (rect x D Ahat A * (stepProb M x A x' * (sel x' D D' * V x' D'))) ≤
          idealLaw y x Ahat * (rect x D Ahat A * (stepProb M x A x' * (sel x' D D' *
            (h x' D + Lh * (1 - frac D) + 2 * Lh * max (frac D - frac D') 0)))) := by
        intro Ahat A x' D'
        by_cases hAhat : 0 < idealLaw y x Ahat
        · by_cases hA : 0 < rect x D Ahat A
          · by_cases hx' : 0 < stepProb M x A x'
            · by_cases hD' : 0 < sel x' D D'
              · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD'.le) hx'.le) hA.le) hAhat.le
                have hD'mem : D' ∈ 𝒟 :=
                  hmem x' D' (charged_step hy0 hsel hrect S0 Dinit hc hAhat hA hx' hD')
                have hlip_abs : h x' D' - h x' D ≤ Lh * |frac D' - frac D| := by
                  rcases hC2_mono Ahat A x' D' hAhat hA hx' hD' with hsub | hsub
                  · have hl := hLip D hDmem D' hD'mem hsub x'
                    have hf_le : frac D ≤ frac D' := by
                      unfold frac
                      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hNpos.le
                    rw [abs_of_nonneg (sub_nonneg.mpr hf_le)]
                    exact (le_abs_self _).trans hl
                  · have hl := hLip D' hD'mem D hDmem hsub x'
                    have hf_le : frac D' ≤ frac D := by
                      unfold frac
                      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hNpos.le
                    rw [abs_of_nonpos (sub_nonpos.mpr hf_le)]
                    linarith [(neg_le_abs _).trans hl]
                have hmax_id : |frac D' - frac D| + (frac D - frac D') = 2 * max (frac D - frac D') 0 := by
                  rcases le_total (frac D') (frac D) with hle | hle
                  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
                  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
                dsimp only [V]
                nlinarith
              · have h0 : sel x' D D' = 0 := le_antisymm (not_lt.mp hD') (hsel.1 x' D D')
                simp [h0]
            · have h0 : stepProb M x A x' = 0 :=
                le_antisymm (not_lt.mp hx') (stepProb_nonneg M x A x')
              simp [h0]
          · have h0 : rect x D Ahat A = 0 := le_antisymm (not_lt.mp hA) (hrect.1 x D Ahat A)
            simp [h0]
        · have h0 : idealLaw y x Ahat = 0 :=
            le_antisymm (not_lt.mp hAhat) (idealLaw_nonneg hy0 x Ahat)
          simp [h0]
      calc ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * V x' D'
          ≤ ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ∑ x', stepProb M x A x' * ∑ D', sel x' D D' *
                (h x' D + Lh * (1 - frac D) + 2 * Lh * max (frac D - frac D') 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun Ahat _ => Finset.sum_le_sum fun A _ =>
              Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun D' _ => hpt Ahat A x' D'
        _ = (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ∑ x', stepProb M x A x' * h x' D) +
            Lh * (1 - frac D) +
            2 * Lh * (∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
              ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0) := by
            have h1 : ∀ x',
                ∑ D', sel x' D D' * (h x' D + Lh * (1 - frac D) + 2 * Lh * max (frac D - frac D') 0) =
                  h x' D + Lh * (1 - frac D) + 2 * Lh * ∑ D', sel x' D D' * max (frac D - frac D') 0 := by
              intro x'
              have hexp : ∀ D',
                  sel x' D D' * (h x' D + Lh * (1 - frac D) + 2 * Lh * max (frac D - frac D') 0) =
                    sel x' D D' * (h x' D + Lh * (1 - frac D)) +
                      2 * Lh * (sel x' D D' * max (frac D - frac D') 0) := fun D' => by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hsel.2 x' D, one_mul,
                ← Finset.mul_sum]
            simp_rw [h1]
            have h2 : ∀ A,
                ∑ x', stepProb M x A x' * (h x' D + Lh * (1 - frac D) +
                    2 * Lh * ∑ D', sel x' D D' * max (frac D - frac D') 0) =
                  (∑ x', stepProb M x A x' * h x' D) + Lh * (1 - frac D) +
                    2 * Lh * ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0 := by
              intro A
              have hexp : ∀ x',
                  stepProb M x A x' * (h x' D + Lh * (1 - frac D) +
                      2 * Lh * ∑ D', sel x' D D' * max (frac D - frac D') 0) =
                    stepProb M x A x' * h x' D + stepProb M x A x' * (Lh * (1 - frac D)) +
                      2 * Lh * (stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0) :=
                fun x' => by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, stepProb_sum_one, one_mul,
                ← Finset.mul_sum]
            simp_rw [h2]
            have h3 : ∀ Ahat,
                ∑ A, rect x D Ahat A * ((∑ x', stepProb M x A x' * h x' D) + Lh * (1 - frac D) +
                    2 * Lh * ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0) =
                  (∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' * h x' D) + Lh * (1 - frac D) +
                    2 * Lh * ∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' *
                      ∑ D', sel x' D D' * max (frac D - frac D') 0 := by
              intro Ahat
              have hexp : ∀ A,
                  rect x D Ahat A * ((∑ x', stepProb M x A x' * h x' D) + Lh * (1 - frac D) +
                      2 * Lh * ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0) =
                    rect x D Ahat A * (∑ x', stepProb M x A x' * h x' D) +
                      rect x D Ahat A * (Lh * (1 - frac D)) +
                      2 * Lh * (rect x D Ahat A * ∑ x', stepProb M x A x' *
                        ∑ D', sel x' D D' * max (frac D - frac D') 0) := fun A => by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hrect.2.1 x D Ahat, one_mul,
                ← Finset.mul_sum]
            simp_rw [h3]
            have hexp4 : ∀ Ahat,
                idealLaw y x Ahat * ((∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' * h x' D) +
                    Lh * (1 - frac D) +
                    2 * Lh * ∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' *
                      ∑ D', sel x' D D' * max (frac D - frac D') 0) =
                  idealLaw y x Ahat * (∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' * h x' D) +
                    idealLaw y x Ahat * (Lh * (1 - frac D)) +
                    2 * Lh * (idealLaw y x Ahat * ∑ A, rect x D Ahat A * ∑ x', stepProb M x A x' *
                      ∑ D', sel x' D D' * max (frac D - frac D') 0) := fun Ahat => by ring
            simp_rw [hexp4, Finset.sum_add_distrib, ← Finset.sum_mul, idealLaw_sum_one, one_mul,
              ← Finset.mul_sum]
    -- 3c. Combine 3a, 3b, hC2_exp, and hC3_cov
    have hV_le_h : V x D ≤ denom * h x D + Lh * Kcov / Real.sqrt N := by
      dsimp only [V, denom]
      have hmul := mul_le_mul_of_nonneg_left hC3_cov hLh_pos.le
      have hexp : Lh * (Lcov * h x D + Kcov / Real.sqrt N) =
          Lh * Lcov * h x D + Lh * Kcov / Real.sqrt N := by ring
      linarith
    have hneg_h : -(1 - ρ₂) * h x D ≤
        -((1 - ρ₂) / denom) * V x D + ((1 - ρ₂) * Lh * Kcov / denom) / Real.sqrt N := by
      have hdiv := div_le_div_of_nonneg_right hV_le_h hdenom_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ 1 - ρ₂)
      have halg : (1 - ρ₂) * ((denom * h x D + Lh * Kcov / Real.sqrt N) / denom) =
          (1 - ρ₂) * h x D + ((1 - ρ₂) * Lh * Kcov / denom) / Real.sqrt N := by
        field_simp [hdenom_pos.ne', hsqrtN_pos.ne']
      have halg2 : (1 - ρ₂) * (V x D / denom) = ((1 - ρ₂) / denom) * V x D := by ring
      linarith
    have hc2 := mul_le_mul_of_nonneg_left hC2_exp (by positivity : 0 ≤ 2 * Lh)
    have hcomb :
        ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
            ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * V x' D' ≤
          V x D - (1 - ρ₂) * h x D +
            (Kdrift + 2 * Lh * Kconf + 2 * Lh * Kmono) / Real.sqrt N := by
      dsimp only [V]
      have hring : (Kdrift + 2 * Lh * Kconf) / Real.sqrt N + 2 * Lh * (Kmono / Real.sqrt N) =
          (Kdrift + 2 * Lh * Kconf + 2 * Lh * Kmono) / Real.sqrt N := by ring
      linarith
    have hfinal :
        V x D + (-((1 - ρ₂) / denom) * V x D + ((1 - ρ₂) * Lh * Kcov / denom) / Real.sqrt N) +
          (Kdrift + 2 * Lh * Kconf + 2 * Lh * Kmono) / Real.sqrt N =
        ρ₁ * V x D + K₁ / Real.sqrt N := by
      dsimp only [ρ₁, K₁]
      ring
    linarith
  -- Step 4: EV (t + 1) ≤ ρ₁ * EV t + K₁ / √N
  have hEV_succ : ∀ t, EV (t + 1) ≤ ρ₁ * EV t + K₁ / Real.sqrt N := by
    intro t
    have hEV_rew : EV (t + 1) =
        ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
          (∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
            ∑ x', stepProb M z.1 A x' * ∑ D', sel x' D D' * V x' D') := by
      dsimp only [EV, focusLaw]
      calc ∑ z' : (Fin N → S) × Finset (Fin N), ∑ D' : Finset (Fin N),
              ((∑ z, focusLaw M y sel rect S0 Dinit t z * focusStep M y sel rect z z') *
                sel z'.1 z'.2 D') * V z'.1 D'
          = ∑ x' : Fin N → S, ∑ D : Finset (Fin N), ∑ D' : Finset (Fin N),
              ∑ z, focusLaw M y sel rect S0 Dinit t z *
                (sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
                  ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x') *
                sel x' D D' * V x' D' := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun D _ =>
                Finset.sum_congr rfl fun D' _ => ?_
              unfold focusStep
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ z, ∑ D : Finset (Fin N), ∑ x' : Fin N → S, ∑ D' : Finset (Fin N),
              focusLaw M y sel rect S0 Dinit t z *
                (sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
                  ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x') *
                sel x' D D' * V x' D' := by
              trans ∑ x' : Fin N → S, ∑ D : Finset (Fin N), ∑ z, ∑ D' : Finset (Fin N),
                focusLaw M y sel rect S0 Dinit t z *
                  (sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
                    ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x') *
                  sel x' D D' * V x' D'
              · refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun D _ => Finset.sum_comm
              trans ∑ x' : Fin N → S, ∑ z, ∑ D : Finset (Fin N), ∑ D' : Finset (Fin N),
                focusLaw M y sel rect S0 Dinit t z *
                  (sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
                    ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x') *
                  sel x' D D' * V x' D'
              · refine Finset.sum_congr rfl fun x' _ => Finset.sum_comm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
        _ = ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
              (∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
                ∑ x', stepProb M z.1 A x' * ∑ D', sel x' D D' * V x' D') := by
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun D _ => ?_
              have hpull : ∀ x',
                  ∑ D' : Finset (Fin N),
                    focusLaw M y sel rect S0 Dinit t z *
                      (sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
                        ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x') *
                      sel x' D D' * V x' D' =
                  (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
                    (∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
                      (stepProb M z.1 A x' * ∑ D', sel x' D D' * V x' D')) := by
                intro x'
                have hexp : ∀ D',
                    focusLaw M y sel rect S0 Dinit t z *
                      (sel z.1 z.2 D * ∑ Ahat, idealLaw y z.1 Ahat *
                        ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x') *
                      sel x' D D' * V x' D' =
                    ((focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
                      (∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A * stepProb M z.1 A x')) *
                      (sel x' D D' * V x' D') := fun D' => by ring
                simp_rw [hexp, ← Finset.mul_sum]
                rw [mul_assoc]
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun Ahat _ => ?_
                rw [mul_assoc, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun A _ => by ring
              simp_rw [hpull, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun Ahat _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← Finset.mul_sum]
    have hweight_sum : ∑ z, ∑ D, focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D = 1 := by
      simp_rw [← Finset.mul_sum, hsel.2, mul_one]
      exact focusLaw_sum_one hsel hrect S0 Dinit t
    rw [hEV_rew]
    calc ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
            (∑ Ahat, idealLaw y z.1 Ahat * ∑ A, rect z.1 D Ahat A *
              ∑ x', stepProb M z.1 A x' * ∑ D', sel x' D D' * V x' D')
        ≤ ∑ z, ∑ D, (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
            (ρ₁ * V z.1 D + K₁ / Real.sqrt N) := by
          refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun D _ => ?_
          have hnn : 0 ≤ focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D :=
            mul_nonneg (focusLaw_nonneg hy0 hsel hrect S0 Dinit t z) (hsel.1 z.1 z.2 D)
          by_cases hpos : 0 < focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D
          · exact mul_le_mul_of_nonneg_left (hpair_drift z.1 D ⟨t, z.2, hpos⟩) hpos.le
          · have h0 : focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D = 0 :=
              le_antisymm (not_lt.mp hpos) hnn
            simp [h0]
      _ = ρ₁ * EV t + K₁ / Real.sqrt N := by
          have hexp : ∀ z D,
              (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) *
                (ρ₁ * V z.1 D + K₁ / Real.sqrt N) =
              ρ₁ * ((focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) * V z.1 D) +
                (focusLaw M y sel rect S0 Dinit t z * sel z.1 z.2 D) * (K₁ / Real.sqrt N) :=
            fun z D => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          simp_rw [← Finset.sum_mul]
          rw [hweight_sum, one_mul]
  -- Step 5: Telescoping Cesàro bound on EV
  have hEV_cesaro : ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, EV t ≤
        EV 0 / ((1 - ρ₁) * T) + K₁ / ((1 - ρ₁) * Real.sqrt N) := by
    intro T hT
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hsum : (1 - ρ₁) * ∑ t ∈ Finset.range T, EV t ≤ EV 0 + (T : ℝ) * (K₁ / Real.sqrt N) := by
      have h1 : ∀ t, (1 - ρ₁) * EV t ≤ EV t - EV (t + 1) + K₁ / Real.sqrt N := fun t => by
        linarith [hEV_succ t]
      calc (1 - ρ₁) * ∑ t ∈ Finset.range T, EV t
          = ∑ t ∈ Finset.range T, (1 - ρ₁) * EV t := Finset.mul_sum _ _ _
        _ ≤ ∑ t ∈ Finset.range T, (EV t - EV (t + 1) + K₁ / Real.sqrt N) :=
            Finset.sum_le_sum fun t _ => h1 t
        _ = (∑ t ∈ Finset.range T, (EV t - EV (t + 1))) + (T : ℝ) * (K₁ / Real.sqrt N) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (EV 0 - EV T) + (T : ℝ) * (K₁ / Real.sqrt N) := by
            rw [Finset.sum_range_sub' EV T]
        _ ≤ EV 0 + (T : ℝ) * (K₁ / Real.sqrt N) := by linarith [hEV_nn T]
    have hdiv := div_le_div_of_nonneg_right hsum (mul_pos h1mρ₁_pos hTpos).le
    have hLHS2 : ((1 - ρ₁) * ∑ t ∈ Finset.range T, EV t) / ((1 - ρ₁) * T) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, EV t := by
      field_simp [h1mρ₁_pos.ne', hTpos.ne']
    have hRHS : (EV 0 + (T : ℝ) * (K₁ / Real.sqrt N)) / ((1 - ρ₁) * T) =
        EV 0 / ((1 - ρ₁) * T) + K₁ / ((1 - ρ₁) * Real.sqrt N) := by
      field_simp [h1mρ₁_pos.ne', hTpos.ne', hsqrtN_pos.ne']
    linarith
  -- Step 6: Pass to liminf
  let CV : ℝ := rmax M * (1 / Kdist + 2 / Lh)
  have hCV_nn : 0 ≤ CV := by positivity
  let B : ℝ := rmax M * ((1 / Kdist + 2 / Lh) * (K₁ / (1 - ρ₁)) + 2 * Kconf) * (1 / Real.sqrt N)
  have hT_lower : ∀ T : ℕ, 1 ≤ T →
      lpObjective M y - B - CV * (EV 0 / ((1 - ρ₁) * T)) ≤
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, focusReward M y sel rect S0 Dinit t := by
    intro T hT
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have havg_gap :
        lpObjective M y - (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, focusReward M y sel rect S0 Dinit t ≤
          CV * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, EV t) + 2 * rmax M * Kconf / Real.sqrt N := by
      have h1 : lpObjective M y -
            (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, focusReward M y sel rect S0 Dinit t =
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (lpObjective M y - focusReward M y sel rect S0 Dinit t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
        have hcancel : (1 / (T : ℝ)) * ((T : ℝ) * lpObjective M y) = lpObjective M y := by
          field_simp [hTpos.ne']
        rw [hcancel]
      rw [h1]
      calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
              (lpObjective M y - focusReward M y sel rect S0 Dinit t)
          ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
              (CV * EV t + 2 * rmax M * Kconf / Real.sqrt N) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hstep_gap t) (by positivity)
        _ = CV * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, EV t) + 2 * rmax M * Kconf / Real.sqrt N := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_add]
            field_simp [hTpos.ne', hsqrtN_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (hEV_cesaro T hT) hCV_nn
    have halg : CV * (K₁ / ((1 - ρ₁) * Real.sqrt N)) + 2 * rmax M * Kconf / Real.sqrt N = B := by
      dsimp only [CV, B]
      field_simp [h1mρ₁_pos.ne', hsqrtN_pos.ne']
    linarith
  let u : ℕ → ℝ := fun T => (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, focusReward M y sel rect S0 Dinit t
  have hu_le : ∀ T, u T ≤ rmax M := by
    intro T
    by_cases hT : T = 0
    · subst hT; simp [u, hrmax_nn]
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      calc u T
          ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, rmax M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
              (le_abs_self _).trans (abs_focusReward_le_rmax hN hy0 hsel hrect S0 Dinit t))
              (by positivity)
        _ = rmax M := by simp [hTpos.ne']
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop hu_le
  have hlim_lower : Filter.Tendsto
      (fun T : ℕ => lpObjective M y - B - CV * (EV 0 / ((1 - ρ₁) * T)))
      Filter.atTop (nhds (lpObjective M y - B)) := by
    have hinv : Filter.Tendsto (fun T : ℕ => (T : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hterm : Filter.Tendsto (fun T : ℕ => CV * (EV 0 / ((1 - ρ₁) * T)))
        Filter.atTop (nhds 0) := by
      have hrew : (fun T : ℕ => CV * (EV 0 / ((1 - ρ₁) * T))) =
          fun T : ℕ => (CV * EV 0 / (1 - ρ₁)) * (T : ℝ)⁻¹ := by
        ext T
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [hrew]
      simpa using hinv.const_mul (CV * EV 0 / (1 - ρ₁))
    simpa using tendsto_const_nhds.sub hterm
  have hliminf_ge : lpObjective M y - B ≤ focusRminus M y sel rect S0 Dinit := by
    unfold focusRminus cesaroLiminf
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev1 : ∀ᶠ T : ℕ in Filter.atTop,
        lpObjective M y - B - ε < lpObjective M y - B - CV * (EV 0 / ((1 - ρ₁) * T)) :=
      hlim_lower.eventually (lt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ T : ℕ in Filter.atTop, 1 ≤ T := Filter.eventually_ge_atTop 1
    have hev : ∀ᶠ T : ℕ in Filter.atTop, lpObjective M y - B - ε ≤ u T :=
      (hev1.and hev2).mono fun T ⟨h1, h2⟩ => le_trans h1.le (hT_lower T h2)
    have hle := Filter.le_liminf_of_le hcobdd hev
    linarith
  rw [Rrel_eq_lpObjective hy]
  dsimp only [B, K₁, ρ₁, denom] at hliminf_ge
  linarith

private lemma lamW_ge_one [Nonempty S] (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y)) :
    1 ≤ lamW M y := by
  obtain ⟨s0⟩ := ‹Nonempty S›
  let u0 : S → ℝ := Pi.single s0 (1 : ℝ)
  have hu0_norm : ∑ s : S, u0 s ^ 2 = 1 := by
    simp [u0, Pi.single_apply]
  have hu0_dot : u0 ⬝ᵥ u0 = 1 := by
    simp [dotProduct, u0, Pi.single_apply]
  have h1 : 1 ≤ u0 ⬝ᵥ (W M y *ᵥ u0) := by
    rw [← hu0_dot]
    exact (lemma_11 M hα0 hα1 hy hU).2.2 u0
  have hbdd : BddAbove (Set.range fun u : {u : S → ℝ // ∑ s, u s ^ 2 = 1} =>
      u.1 ⬝ᵥ (W M y *ᵥ u.1)) := by
    refine ⟨∑ s : S, ∑ t : S, |W M y s t|, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hu_abs : ∀ s : S, |u.1 s| ≤ 1 := by
      intro s
      have hsq : u.1 s ^ 2 ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun t : S => u.1 t ^ 2)
          (fun t _ => sq_nonneg (u.1 t)) (Finset.mem_univ s)
        linarith [u.2]
      have hsq' : |u.1 s| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (u.1 s)]
    calc u.1 ⬝ᵥ (W M y *ᵥ u.1)
        = ∑ s : S, ∑ t : S, u.1 s * (W M y s t * u.1 t) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ s : S, ∑ t : S, |u.1 s * (W M y s t * u.1 t)| :=
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => le_abs_self _
      _ ≤ ∑ s : S, ∑ t : S, |W M y s t| := by
            refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := hu_abs s
            have h2 := hu_abs t
            calc |u.1 s| * (|W M y s t| * |u.1 t|)
                ≤ 1 * (|W M y s t| * 1) :=
                  mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) zero_le_one
              _ = |W M y s t| := by ring
  exact h1.trans (le_ciSup (f := fun u : {u : S → ℝ // ∑ s, u s ^ 2 = 1} => u.1 ⬝ᵥ (W M y *ᵥ u.1))
    hbdd ⟨u0, hu0_norm⟩)

private lemma set_exp_const_bound {lam s β : ℝ} (hlam1 : 1 ≤ lam) (hs1 : 1 ≤ s)
    (hβ_pos : 0 < β) (hβ_le_half : β ≤ 1 / 2) :
    (1 / (1 / Real.sqrt s) + 2 / (2 * Real.sqrt lam)) *
        ((2 * Real.sqrt lam + 2 * (2 * Real.sqrt lam) * 2 +
            2 * (2 * Real.sqrt lam) * ((Real.sqrt s + 2 + (β + 1) * s) / β) +
            (1 - (1 - 1 / (2 * lam))) * (2 * Real.sqrt lam) * (2 / β) /
              (1 + (2 * Real.sqrt lam) * (Real.sqrt s / β))) /
          (1 - (1 - (1 - (1 - 1 / (2 * lam))) /
            (1 + (2 * Real.sqrt lam) * (Real.sqrt s / β))))) +
        2 * 2 ≤
      256 * lam ^ 2 * s ^ 2 / β ^ 2 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hsqrtL_ge1 : 1 ≤ Real.sqrt lam := by simpa using Real.sqrt_le_sqrt hlam1
  have hsqrtL_pos : 0 < Real.sqrt lam := lt_of_lt_of_le zero_lt_one hsqrtL_ge1
  have hsqrtL_sq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
  have hsqrtL_le_lam : Real.sqrt lam ≤ lam := by
    have := mul_le_mul_of_nonneg_right hsqrtL_ge1 hsqrtL_pos.le
    linarith only [this, hsqrtL_sq]
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsqrtS_ge1 : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs1
  have hsqrtS_pos : 0 < Real.sqrt s := lt_of_lt_of_le zero_lt_one hsqrtS_ge1
  have hsqrtS_sq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
  have hsqrtS_le_s : Real.sqrt s ≤ s := by
    have := mul_le_mul_of_nonneg_right hsqrtS_ge1 hsqrtS_pos.le
    linarith only [this, hsqrtS_sq]
  set d : ℝ := 1 + (2 * Real.sqrt lam) * (Real.sqrt s / β)
  have hd_pos : 0 < d := by positivity
  set km : ℝ := (Real.sqrt s + 2 + (β + 1) * s) / β
  have hkm_nn : 0 ≤ km := by positivity
  have hfrac_id :
      (2 * Real.sqrt lam + 2 * (2 * Real.sqrt lam) * 2 +
          2 * (2 * Real.sqrt lam) * km +
          (1 - (1 - 1 / (2 * lam))) * (2 * Real.sqrt lam) * (2 / β) / d) /
        (1 - (1 - (1 - (1 - 1 / (2 * lam))) / d)) =
      (2 * lam * d) * (2 * Real.sqrt lam + 8 * Real.sqrt lam + 4 * Real.sqrt lam * km) +
        4 * Real.sqrt lam / β := by
    have hsub1 : (1 : ℝ) - (1 - 1 / (2 * lam)) = 1 / (2 * lam) := by ring
    have hsub2 : (1 : ℝ) - (1 - (1 / (2 * lam)) / d) = 1 / (2 * lam * d) := by
      field_simp [hlam_pos.ne', hd_pos.ne']; ring
    rw [hsub1, hsub2]
    field_simp [hlam_pos.ne', hd_pos.ne', hβ_pos.ne']
    ring
  rw [hfrac_id]
  have hd_le : d ≤ (5 / 2) * (Real.sqrt lam * Real.sqrt s / β) := by
    have h1 : 1 ≤ (1 / 2) * (Real.sqrt lam * Real.sqrt s / β) := by
      have hprod : 1 ≤ Real.sqrt lam * Real.sqrt s := by
        simpa using mul_le_mul hsqrtL_ge1 hsqrtS_ge1 zero_le_one hsqrtL_pos.le
      have h2β : 2 * β ≤ Real.sqrt lam * Real.sqrt s := by linarith only [hβ_le_half, hprod]
      rw [show (1 / 2) * (Real.sqrt lam * Real.sqrt s / β) =
        (Real.sqrt lam * Real.sqrt s) / (2 * β) by ring]
      rw [one_le_div (by positivity)]
      exact h2β
    have hrew : d = 1 + 2 * (Real.sqrt lam * Real.sqrt s / β) := by
      dsimp only [d]; ring
    linarith only [h1, hrew]
  have hfac1 : 2 * lam * d ≤ 5 * (lam * Real.sqrt lam * Real.sqrt s / β) := by
    have hmul := mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 2 * lam)
    have hR : 2 * lam * ((5 / 2) * (Real.sqrt lam * Real.sqrt s / β)) =
        5 * (lam * Real.sqrt lam * Real.sqrt s / β) := by ring
    linarith only [hmul, hR]
  have hkm_le : km ≤ (9 / 2) * (s / β) := by
    dsimp only [km]
    rw [show (9 / 2) * (s / β) = ((9 / 2) * s) / β by ring]
    refine div_le_div_of_nonneg_right ?_ hβ_pos.le
    have hβs : (β + 1) * s ≤ (3 / 2) * s :=
      mul_le_mul_of_nonneg_right (by linarith only [hβ_le_half]) hs_pos.le
    linarith only [hsqrtS_le_s, hs1, hβs]
  have hKsum_le : 2 * Real.sqrt lam + 8 * Real.sqrt lam + 4 * Real.sqrt lam * km ≤
      23 * (Real.sqrt lam * s / β) := by
    have h10 : 10 * Real.sqrt lam ≤ 5 * (Real.sqrt lam * s / β) := by
      rw [show 5 * (Real.sqrt lam * s / β) = (5 * Real.sqrt lam * s) / β by ring]
      rw [le_div_iff₀ hβ_pos]
      have h2βs : 2 * β ≤ s := by linarith only [hβ_le_half, hs1]
      have hmul := mul_le_mul_of_nonneg_left h2βs (by positivity : 0 ≤ 5 * Real.sqrt lam)
      linarith only [hmul]
    have h4km : 4 * Real.sqrt lam * km ≤ 18 * (Real.sqrt lam * s / β) := by
      have hmul := mul_le_mul_of_nonneg_left hkm_le (by positivity : 0 ≤ 4 * Real.sqrt lam)
      have hR : 4 * Real.sqrt lam * ((9 / 2) * (s / β)) = 18 * (Real.sqrt lam * s / β) := by ring
      linarith only [hmul, hR]
    linarith only [h10, h4km]
  have hprod1 : (2 * lam * d) * (2 * Real.sqrt lam + 8 * Real.sqrt lam + 4 * Real.sqrt lam * km) ≤
      115 * (lam ^ 2 * s * Real.sqrt s / β ^ 2) := by
    have hmul := mul_le_mul hfac1 hKsum_le (by positivity) (by positivity)
    have hR : 5 * (lam * Real.sqrt lam * Real.sqrt s / β) * (23 * (Real.sqrt lam * s / β)) =
        115 * (lam ^ 2 * s * Real.sqrt s / β ^ 2) := by
      have : 5 * (lam * Real.sqrt lam * Real.sqrt s / β) * (23 * (Real.sqrt lam * s / β)) =
          115 * (lam * (Real.sqrt lam * Real.sqrt lam) * s * Real.sqrt s / β ^ 2) := by ring
      rw [this, hsqrtL_sq]; ring
    linarith only [hmul, hR]
  have hLhKcov : 4 * Real.sqrt lam / β ≤ 2 * (lam ^ 2 * s * Real.sqrt s / β ^ 2) := by
    rw [show 2 * (lam ^ 2 * s * Real.sqrt s / β ^ 2) =
      (2 * lam ^ 2 * s * Real.sqrt s) / β ^ 2 by ring]
    rw [div_le_div_iff₀ hβ_pos (sq_pos_of_pos hβ_pos)]
    have hlam_sq : Real.sqrt lam ≤ lam ^ 2 := by
      have hlsq : lam ≤ lam ^ 2 := by
        have := mul_le_mul_of_nonneg_right hlam1 hlam_pos.le
        linarith only [this, show lam * lam = lam ^ 2 by ring]
      linarith only [hsqrtL_le_lam, hlsq]
    have hs_prod : 1 ≤ s * Real.sqrt s := by
      simpa using mul_le_mul hs1 hsqrtS_ge1 zero_le_one hs_pos.le
    have h1 : 4 * Real.sqrt lam * β ≤ 2 * Real.sqrt lam := by
      have := mul_le_mul_of_nonneg_left hβ_le_half (by positivity : 0 ≤ 4 * Real.sqrt lam)
      linarith only [this]
    have h2 : 2 * Real.sqrt lam ≤ 2 * lam ^ 2 * s * Real.sqrt s := by
      have h2a := mul_le_mul hlam_sq hs_prod zero_le_one (by positivity : 0 ≤ lam ^ 2)
      linarith only [h2a]
    have h3 : 4 * Real.sqrt lam * β ^ 2 = (4 * Real.sqrt lam * β) * β := by ring
    have h4 : 2 * lam ^ 2 * s * Real.sqrt s * β = (2 * lam ^ 2 * s * Real.sqrt s) * β := by ring
    have hfin := mul_le_mul_of_nonneg_right (le_trans h1 h2) hβ_pos.le
    linarith only [hfin, h3, h4]
  have hK1_le : (2 * lam * d) * (2 * Real.sqrt lam + 8 * Real.sqrt lam + 4 * Real.sqrt lam * km) +
      4 * Real.sqrt lam / β ≤ 117 * (lam ^ 2 * s * Real.sqrt s / β ^ 2) := by
    linarith only [hprod1, hLhKcov]
  have hfront_le : 1 / (1 / Real.sqrt s) + 2 / (2 * Real.sqrt lam) ≤ 2 * Real.sqrt s := by
    have h1 : 1 / (1 / Real.sqrt s) = Real.sqrt s := by field_simp [hsqrtS_pos.ne']
    have h2 : 2 / (2 * Real.sqrt lam) = 1 / Real.sqrt lam := by field_simp [hsqrtL_pos.ne']
    have h3 : 1 / Real.sqrt lam ≤ 1 := by rw [div_le_one hsqrtL_pos]; exact hsqrtL_ge1
    linarith only [h1, h2, h3, hsqrtS_ge1]
  have hprod2 : (1 / (1 / Real.sqrt s) + 2 / (2 * Real.sqrt lam)) *
      ((2 * lam * d) * (2 * Real.sqrt lam + 8 * Real.sqrt lam + 4 * Real.sqrt lam * km) +
        4 * Real.sqrt lam / β) ≤
      234 * (lam ^ 2 * s ^ 2 / β ^ 2) := by
    have hmul := mul_le_mul hfront_le hK1_le (by positivity) (by positivity)
    have hR : 2 * Real.sqrt s * (117 * (lam ^ 2 * s * Real.sqrt s / β ^ 2)) =
        234 * (lam ^ 2 * s ^ 2 / β ^ 2) := by
      have : 2 * Real.sqrt s * (117 * (lam ^ 2 * s * Real.sqrt s / β ^ 2)) =
          234 * (lam ^ 2 * s * (Real.sqrt s * Real.sqrt s) / β ^ 2) := by ring
      rw [this, hsqrtS_sq]; ring
    linarith only [hmul, hR]
  have h4_le : (4 : ℝ) ≤ 1 * (lam ^ 2 * s ^ 2 / β ^ 2) := by
    rw [one_mul, le_div_iff₀ (sq_pos_of_pos hβ_pos)]
    have hβsq : 4 * β ^ 2 ≤ 1 := by
      have h1 := mul_le_mul hβ_le_half hβ_le_half hβ_pos.le (by norm_num)
      have h2 : β * β = β ^ 2 := by ring
      linarith only [h1, h2]
    have hls : 1 ≤ lam ^ 2 * s ^ 2 := by
      have h1 : 1 ≤ lam * s := by
        simpa using mul_le_mul hlam1 hs1 zero_le_one hlam_pos.le
      have h2 := mul_le_mul h1 h1 zero_le_one (by positivity)
      have h3 : lam * s * (lam * s) = lam ^ 2 * s ^ 2 := by ring
      linarith only [h2, h3]
    linarith only [hβsq, hls]
  have hpos_term : 0 ≤ lam ^ 2 * s ^ 2 / β ^ 2 := by positivity
  have htarget : 256 * (lam ^ 2 * s ^ 2 / β ^ 2) = 256 * lam ^ 2 * s ^ 2 / β ^ 2 := by ring
  linarith only [hprod2, h4_le, hpos_term, htarget]

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N k : ℕ} (hN : 1 ≤ N) (hk : (k : ℝ) = α * N)
    (sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hsel : IsSetExpansionSelector α y sel)
    (rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hrect : IsRectifier k rect)
    (S0 : Fin N → S) :
    Rrel M α - focusRminus M y sel rect S0 ∅ ≤
      256 * rmax M * lamW M y ^ 2 * (Fintype.card S : ℝ) ^ 2 / (beta α ^ 2 * Real.sqrt N) := by
  have hy0 : ∀ s a, 0 ≤ y s a := hy.1.2.2.2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hsqrtN_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt hNge1
  have hsqrtN_pos : (0 : ℝ) < Real.sqrt N := lt_of_lt_of_le zero_lt_one hsqrtN_ge1
  have hsqrtN_le_N : Real.sqrt N ≤ N := by
    nlinarith [Real.mul_self_sqrt hNpos.le]
  have h1N_le : 1 / (N : ℝ) ≤ 1 / Real.sqrt N :=
    one_div_le_one_div_of_le hsqrtN_pos hsqrtN_le_N
  let lam : ℝ := lamW M y
  let s : ℝ := (Fintype.card S : ℝ)
  let β : ℝ := beta α
  have hlam1 : 1 ≤ lam := lamW_ge_one M hα0 hα1 hy hU
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hsqrtL_ge1 : 1 ≤ Real.sqrt lam := by simpa using Real.sqrt_le_sqrt hlam1
  have hsqrtL_pos : 0 < Real.sqrt lam := lt_of_lt_of_le zero_lt_one hsqrtL_ge1
  have hsqrtL_sq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
  have hsqrtL_le_lam : Real.sqrt lam ≤ lam := by nlinarith
  have hs1 : 1 ≤ s := Nat.one_le_cast.mpr Fintype.card_pos
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hsqrtS_ge1 : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs1
  have hsqrtS_pos : 0 < Real.sqrt s := lt_of_lt_of_le zero_lt_one hsqrtS_ge1
  have hsqrtS_sq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
  have hsqrtS_le_s : Real.sqrt s ≤ s := by nlinarith
  have hβ_pos : 0 < β := lt_min hα0 (by linarith)
  have hβ_le_half : β ≤ 1 / 2 := by
    have h1 : β ≤ α := min_le_left α (1 - α)
    have h2 : β ≤ 1 - α := min_le_right α (1 - α)
    linarith
  let ρ₂ : ℝ := 1 - 1 / (2 * lam)
  let Kdrift : ℝ := 2 * Real.sqrt lam
  let Kdist : ℝ := 1 / Real.sqrt s
  let Lh : ℝ := 2 * Real.sqrt lam
  let Kconf : ℝ := 2
  let Kmono : ℝ := (Real.sqrt s + 2 + (β + 1) * s) / β
  let Lcov : ℝ := Real.sqrt s / β
  let Kcov : ℝ := 2 / β
  have hLyap : IsSubsetLyapunov (N := N) M y Set.univ (hW M y) ρ₂ Kdrift Kdist Lh :=
    (lemma_2 M hα0 hα1 hy hU hN S0 ∅ ∅ Subset.rfl).2.2.2
  have hcharged_sel : ∀ x D, IsChargedPair M y sel rect S0 ∅ x D →
      ∃ Dprev, 0 < sel x Dprev D := by
    intro x D ⟨t, Dprev, hpos⟩
    refine ⟨Dprev, ?_⟩
    by_contra hle; push Not at hle
    have h0 : sel x Dprev D = 0 := le_antisymm hle (hsel.1.1 x Dprev D)
    rw [h0, mul_zero] at hpos; linarith
  have hC1 : ∀ x D, IsChargedPair M y sel rect S0 ∅ x D →
      ∃ Dsub : (Fin N → Bool) → (Fin N → Bool) → Finset (Fin N),
        (∀ Ahat A, 0 < idealLaw y x Ahat → 0 < rect x D Ahat A →
          Dsub Ahat A ⊆ D ∧ Dsub Ahat A ∈ (Set.univ : Set (Finset (Fin N))) ∧
            ∀ i ∈ Dsub Ahat A, A i = Ahat i) ∧
        ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A * frac (D \ Dsub Ahat A) ≤
          Kconf / Real.sqrt N := by
    intro x D hc
    obtain ⟨Dprev, hD⟩ := hcharged_sel x D hc
    refine ⟨fun Ahat A => D.filter fun i => A i = Ahat i, ?_, ?_⟩
    · intro Ahat A _ _
      exact ⟨Finset.filter_subset _ _, Set.mem_univ _, fun i hi => (Finset.mem_filter.mp hi).2⟩
    · have hl3 := lemma_3 M hα0 hα1 hy hU hN hk sel hsel rect hrect x Dprev D hD
      have h2 : 1 / Real.sqrt N + 1 / (N : ℝ) ≤ Kconf / Real.sqrt N := by
        dsimp only [Kconf]
        have : (2 : ℝ) / Real.sqrt N = 1 / Real.sqrt N + 1 / Real.sqrt N := by ring
        linarith
      exact hl3.trans h2
  have hC2 : ∀ x D, IsChargedPair M y sel rect S0 ∅ x D →
      (∀ Ahat A x' D', 0 < idealLaw y x Ahat → 0 < rect x D Ahat A → 0 < stepProb M x A x' →
          0 < sel x' D D' → D ⊆ D' ∨ D' ⊆ D) ∧
      ∑ Ahat, idealLaw y x Ahat * ∑ A, rect x D Ahat A *
          ∑ x', stepProb M x A x' * ∑ D', sel x' D D' * max (frac D - frac D') 0 ≤
        Kmono / Real.sqrt N := by
    intro x D hc
    obtain ⟨Dprev, hD⟩ := hcharged_sel x D hc
    refine ⟨?_, ?_⟩
    · intro _ _ x' D' _ _ _ hD'
      have hs := hsel.2 x' D D' hD'
      by_cases hpos : 0 < slack α y x' D
      · exact Or.inl (hs.1 hpos).1
      · exact Or.inr (hs.2 hpos).1
    · have hl4 := lemma_4 M hα0 hα1 hy hU hN hk sel hsel rect hrect x Dprev D hD
      have hle : (Real.sqrt s + 1) / (β * Real.sqrt N) + (1 + (β + 1) * s) / (β * N) ≤
          Kmono / Real.sqrt N := by
        have hpos_num : 0 ≤ (1 + (β + 1) * s) / β := by positivity
        have hstep : (1 + (β + 1) * s) / (β * N) ≤ (1 + (β + 1) * s) / (β * Real.sqrt N) := by
          have h1 : (1 + (β + 1) * s) / (β * N) = ((1 + (β + 1) * s) / β) * (1 / (N : ℝ)) := by
            field_simp [hβ_pos.ne', hNpos.ne']
          have h2 : (1 + (β + 1) * s) / (β * Real.sqrt N) =
              ((1 + (β + 1) * s) / β) * (1 / Real.sqrt N) := by
            field_simp [hβ_pos.ne', hsqrtN_pos.ne']
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left h1N_le hpos_num
        have hadd : (Real.sqrt s + 1) / (β * Real.sqrt N) +
              (1 + (β + 1) * s) / (β * Real.sqrt N) = Kmono / Real.sqrt N := by
          dsimp only [Kmono]
          field_simp [hβ_pos.ne', hsqrtN_pos.ne']
          ring
        linarith
      exact hl4.trans hle
  have hC3 : ∀ x D, IsChargedPair M y sel rect S0 ∅ x D →
      1 - frac D ≤ Lcov * hW M y x D + Kcov / Real.sqrt N := by
    intro x D hc
    obtain ⟨Dprev, hD⟩ := hcharged_sel x D hc
    have hl5 := lemma_5 M hα0 hα1 hy hU hN sel hsel x Dprev D hD
    have hstep : 2 / (β * N) ≤ Kcov / Real.sqrt N := by
      dsimp only [Kcov]
      have h1 : 2 / (β * N) = (2 / β) * (1 / (N : ℝ)) := by field_simp [hβ_pos.ne', hNpos.ne']
      have h2 : (2 / β) / Real.sqrt N = (2 / β) * (1 / Real.sqrt N) := by
        field_simp [hβ_pos.ne', hsqrtN_pos.ne']
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left h1N_le (by positivity)
    linarith
  have hmeta := meta_theorem_Rrel M hy hN S0 ∅ sel hsel.1 rect hrect
    Set.univ (hW M y) ρ₂ Kdrift Kdist Lh Kconf Kmono Lcov Kcov
    hLyap (Set.mem_univ _) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun _ _ _ => Set.mem_univ _) hC1 hC2 hC3
  have hconst_le := set_exp_const_bound hlam1 hs1 hβ_pos hβ_le_half
  have hrmax_nn : 0 ≤ rmax M := rmax_nonneg M
  have hfinal_mul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hconst_le hrmax_nn)
    (by positivity : 0 ≤ 1 / Real.sqrt N)
  have hRHS_eq : rmax M * (256 * lam ^ 2 * s ^ 2 / β ^ 2) * (1 / Real.sqrt N) =
      256 * rmax M * lamW M y ^ 2 * (Fintype.card S : ℝ) ^ 2 / (beta α ^ 2 * Real.sqrt N) := by
    dsimp only [lam, s, β]
    field_simp [hβ_pos.ne', hsqrtN_pos.ne']
  exact hmeta.trans (hfinal_mul.trans_eq hRHS_eq)
