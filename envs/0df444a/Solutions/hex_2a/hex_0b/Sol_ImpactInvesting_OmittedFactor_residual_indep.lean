-- Prove2me | solution 1 for ImpactInvesting.OmittedFactor.residual_indep
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:23:31.141922+00:00
-- url     : https://prove2.me/submissions/55764765-52c6-414b-b978-53c410f0110c

import Mathlib
import Definitions.hex_9c.hex_94.Def_ImpactInvesting_Portfolio_OrderStat
import Definitions.hex_8a.hex_dd.Def_ImpactInvesting_OmittedFactor_Setting

open MeasureTheory ProbabilityTheory

namespace E20
open ImpactInvesting.OmittedFactor
set_option linter.unusedSectionVars false

section
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X lam : Fin N → Ω → ℝ} {μlam σlam ρxlam ρx ρlam ρxlamt : ℝ}

noncomputable def Bm (X : Fin N → Ω → ℝ) : Ω → ℝ := fun ω => (1 / (N : ℝ)) * ∑ j, X j ω

lemma memLp_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (i : Fin N) :
    MemLp (X i) 2 P := (hA2.gaussian.fst.eval i).memLp_two

lemma memLp_lam (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (i : Fin N) :
    MemLp (lam i) 2 P := (hA2.gaussian.snd.eval i).memLp_two

lemma memLp_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) :
    MemLp (Bm X) 2 P := by
  unfold Bm
  exact (memLp_finsetSum _ (fun i _ => memLp_X hA2 i)).const_mul _

lemma cov_XX (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[X j, X m; P] = ρx + (1 - ρx) * (if j = m then 1 else 0) := by
  by_cases h : j = m
  · subst h; rw [covariance_self (memLp_X hA2 j).aemeasurable, hA2.var_X]; simp
  · rw [hA2.cov_X_X j m h]; simp [h]

lemma cov_lX (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[lam j, X m; P] = σlam * (ρxlamt + (ρxlam - ρxlamt) * (if j = m then 1 else 0)) := by
  rw [covariance_comm]
  by_cases h : j = m
  · subst h; rw [hA2.cov_X_lam]; simp; ring
  · rw [hA2.cov_X_lam_cross m j (Ne.symm h)]; simp [h]; ring

lemma cov_Xl (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[X j, lam m; P] = σlam * (ρxlamt + (ρxlam - ρxlamt) * (if m = j then 1 else 0)) := by
  rw [covariance_comm]; exact cov_lX hA2 m j

lemma cov_ll (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (j m : Fin N) :
    cov[lam j, lam m; P] = σlam ^ 2 * (ρlam + (1 - ρlam) * (if j = m then 1 else 0)) := by
  by_cases h : j = m
  · subst h; rw [covariance_self (memLp_lam hA2 j).aemeasurable, hA2.var_lam]; simp
  · rw [hA2.cov_lam_lam j m h]; simp [h]; ring

lemma cov_B_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (m : Fin N) :
    cov[Bm X, X m; P] = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  unfold Bm
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_X hA2 m)]
  simp_rw [cov_XX hA2]
  simp [Finset.sum_add_distrib]
  ring_nf
  simp

lemma cov_X_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (m : Fin N) :
    cov[X m, Bm X; P] = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  rw [covariance_comm]; exact cov_B_X hA2 m

lemma cov_B_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hN : 0 < N) :
    cov[Bm X, Bm X; P] = (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  show cov[fun ω => (1 / (N : ℝ)) * ∑ j, X j ω, Bm X; P] = _
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_B hA2)]
  simp_rw [cov_X_B hA2]
  simp
  field_simp
  simp

lemma cov_lam_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (k : Fin N) :
    cov[lam k, Bm X; P] = σlam * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt) := by
  rw [covariance_comm]
  unfold Bm
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_lam hA2 k)]
  simp_rw [cov_Xl hA2]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
  ring


noncomputable def Rr (a b σ : ℝ) (X lam : Fin N → Ω → ℝ) (k : Fin N) : Ω → ℝ :=
  fun ω => lam k ω - a * σ * X k ω - b * σ * Bm X ω

lemma memLp_R (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b σ : ℝ) (k : Fin N) :
    MemLp (Rr a b σ X lam k) 2 P := by
  unfold Rr
  exact ((memLp_lam hA2 k).sub ((memLp_X hA2 k).const_mul _)).sub ((memLp_B hA2).const_mul _)

lemma cov_R_left (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b σ : ℝ) (k : Fin N)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    cov[Rr a b σ X lam k, Y; P] = cov[lam k, Y; P] - a * σ * cov[X k, Y; P]
      - b * σ * cov[Bm X, Y; P] := by
  unfold Rr
  have h3 := covariance_fun_sub_left (X := fun ω => lam k ω - a * σ * X k ω)
    (Y := fun ω => b * σ * Bm X ω) (Z := Y) (μ := P)
    ((memLp_lam hA2 k).sub ((memLp_X hA2 k).const_mul (a * σ)))
    ((memLp_B hA2).const_mul (b * σ)) hY
  have h4 := covariance_fun_sub_left (X := lam k)
    (Y := fun ω => a * σ * X k ω) (Z := Y) (μ := P)
    (memLp_lam hA2 k) ((memLp_X hA2 k).const_mul (a * σ)) hY
  rw [h3, h4, covariance_const_mul_left, covariance_const_mul_left]

lemma cov_R_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k m : Fin N) :
    cov[Rr a b σlam X lam k, X m; P] = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [cov_R_left hA2 a b σlam k (memLp_X hA2 m), cov_lX hA2, cov_XX hA2, cov_B_X hA2]
  have e : b * (1 / (N : ℝ)) * (1 + ((N : ℝ) - 1) * ρx) = ρxlam - a := by
    field_simp; linear_combination h2
  by_cases h : k = m
  · simp only [h, if_true]
    linear_combination (-σlam) * e
  · simp only [h, if_false]
    linear_combination (-σlam) * e + σlam * h1

lemma cov_R_B (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k : Fin N) :
    cov[Rr a b σlam X lam k, Bm X; P] = 0 := by
  rw [covariance_comm]
  show cov[fun ω => (1 / (N : ℝ)) * ∑ j, X j ω, Rr a b σlam X lam k; P] = 0
  rw [covariance_const_mul_left, covariance_fun_sum_left (fun i => memLp_X hA2 i) (memLp_R hA2 a b σlam k)]
  simp [covariance_comm (X _), cov_R_X hA2 a b hN h1 h2]

lemma cov_R_R (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) (hN : 0 < N)
    (h1 : a * (1 - ρx) = ρxlam - ρxlamt)
    (h2 : b * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - a)) (k l : Fin N) :
    cov[Rr a b σlam X lam k, Rr a b σlam X lam l; P] =
      σlam ^ 2 * (ρlam - a * ρxlamt - b * (1 / (N : ℝ)) * (ρxlam + ((N : ℝ) - 1) * ρxlamt))
      + σlam ^ 2 * ((1 - ρlam) - a * (ρxlam - ρxlamt)) * (if k = l then 1 else 0) := by
  have e1 : cov[Rr a b σlam X lam k, Rr a b σlam X lam l; P]
      = cov[lam l, Rr a b σlam X lam k; P] := by
    rw [covariance_comm, cov_R_left hA2 a b σlam l (memLp_R hA2 a b σlam k)]
    rw [covariance_comm (X l), covariance_comm (Bm X), cov_R_X hA2 a b hN h1 h2,
      cov_R_B hA2 a b hN h1 h2]
    simp
  rw [e1, covariance_comm, cov_R_left hA2 a b σlam k (memLp_lam hA2 l), cov_ll hA2, cov_Xl hA2,
    covariance_comm (Bm X), cov_lam_B hA2]
  have : (if l = k then (1:ℝ) else 0) = if k = l then 1 else 0 := by
    by_cases h : k = l <;> simp [h, eq_comm]
  rw [this]
  ring

lemma hS_zero (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hN : 0 < N)
    (hd : 1 + ((N : ℝ) - 1) * ρx = 0) : ρxlam + ((N : ℝ) - 1) * ρxlamt = 0 := by
  set Z : Ω → ℝ := fun ω => ∑ j, X j ω with hZ
  have hZm : MemLp Z 2 P := memLp_finsetSum _ (fun i _ => memLp_X hA2 i)
  have hcXZ : ∀ j, cov[X j, Z; P] = 1 + ((N : ℝ) - 1) * ρx := by
    intro j
    rw [hZ, covariance_fun_sum_right (fun i => memLp_X hA2 i) (memLp_X hA2 j)]
    simp_rw [cov_XX hA2]
    simp [Finset.sum_add_distrib]
    ring
  have hvar : Var[Z; P] = 0 := by
    rw [← covariance_self hZm.aemeasurable, hZ]
    rw [covariance_fun_sum_left (fun i => memLp_X hA2 i) hZm]
    simp_rw [hcXZ, hd]; simp
  have hae := ae_eq_integral_of_variance_eq_zero hZm hvar
  have hEZ : P[Z] = 0 := by
    rw [hZ, integral_finsetSum]
    · simp [hA2.mean_X]
    · exact fun i _ => (memLp_X hA2 i).integrable (by simp)
  have hk : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨k⟩ := hk
  have h0 : cov[lam k, Z; P] = 0 := by
    unfold covariance
    apply integral_eq_zero_of_ae
    filter_upwards [hae] with ω hω
    simp [hω, hEZ]
  have h1 : cov[lam k, Z; P] = σlam * (ρxlam + ((N : ℝ) - 1) * ρxlamt) := by
    rw [hZ, covariance_fun_sum_right (fun i => memLp_X hA2 i) (memLp_lam hA2 k)]
    simp_rw [cov_lX hA2]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    left; ring
  rw [h0] at h1
  rcases mul_eq_zero.1 h1.symm with h | h
  · exact absurd h hσ.ne'
  · exact h

lemma key_b (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1)
    (hN : 0 < N) :
    ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
      * (1 + ((N : ℝ) - 1) * ρx) = (N : ℝ) * (ρxlam - rhoAdj ρxlam ρx ρxlamt) := by
  have h1 : rhoAdj ρxlam ρx ρxlamt * (1 - ρx) = ρxlam - ρxlamt := by
    unfold rhoAdj; field_simp [(sub_pos.2 hρx).ne']
  set a := rhoAdj ρxlam ρx ρxlamt
  by_cases hd : 1 + ((N : ℝ) - 1) * ρx = 0
  · have hS := hS_zero hA2 hσ hN hd
    rw [hd, mul_zero]
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have : (N : ℝ) * (ρxlam - a) = 0 := by
      linear_combination hS - ((N : ℝ) - 1) * h1 - a * hd
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hN'
    · rw [h]; simp
  · rw [sub_mul, div_mul_cancel₀ _ hd]
    linear_combination ((N : ℝ) - 1) * h1

noncomputable def Lmap (N : ℕ) (a b σ : ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun i => p.2 i - a * σ * p.1 i - b * σ * ((1 / (N : ℝ)) * ∑ j, p.1 j), p.1)
      map_add' := by
        intro p q
        ext i <;> simp [Finset.sum_add_distrib] <;> ring
      map_smul' := by
        intro c p
        ext i
        · simp
          simp only [← Finset.mul_sum]
          ring
        · simp }

lemma gaussian_RX (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (a b : ℝ) :
    HasGaussianLaw (fun ω => ((fun i => Rr a b σlam X lam i ω), (fun j => X j ω))) P := by
  have := hA2.gaussian.map_fun (Lmap N a b σlam)
  have e : (fun ω => ((fun i => Rr a b σlam X lam i ω), (fun j => X j ω))) =
      fun ω => (Lmap N a b σlam) (fun i => X i ω, fun i => lam i ω) := by
    funext ω
    simp only [Lmap, Rr, Bm]
    ext <;> simp
  rw [e]; exact this

lemma indep_R_X (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam)
    (hρx : ρx < 1) :
    IndepFun (fun ω i => Rr (rhoAdj ρxlam ρx ρxlamt)
      ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt)
      σlam X lam i ω) (fun ω i => X i ω) P := by
  refine (gaussian_RX hA2 _ _).indepFun_of_covariance_eval fun i j => ?_
  have hN : 0 < N := Fin.pos i
  have h1 : rhoAdj ρxlam ρx ρxlamt * (1 - ρx) = ρxlam - ρxlamt := by
    unfold rhoAdj; field_simp [(sub_pos.2 hρx).ne']
  exact cov_R_X hA2 _ _ hN h1 (key_b hA2 hσ hρx hN) i j

end
end E20

open E20 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X lam : Fin N → Ω → ℝ) (μlam σlam ρxlam ρx ρlam ρxlamt : ℝ)
    (hA2 : ImpactInvesting.OmittedFactor.IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1) :
    IndepFun
      (fun ω i => lam i ω - ImpactInvesting.OmittedFactor.rhoAdj ρxlam ρx ρxlamt * σlam * X i ω
        - ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - ImpactInvesting.OmittedFactor.rhoAdj ρxlam ρx ρxlamt) * σlam
          * ((1 / (N : ℝ)) * ∑ j, X j ω))
      (fun ω i => X i ω) P :=
  indep_R_X hA2 hσ hρx
