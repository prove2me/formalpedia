-- Prove2me | solution 1 for SingularityLab.MatrixODE.tidal_eq_zero_of_index_avg
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:29:24.836475+00:00
-- url     : https://prove2.me/submissions/beeffb52-0243-4513-98fc-3b9557dcc36a

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_43.hex_1f.Def_SingularityLab_C2ProofContext_MatrixODE_PlateauAverage
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Definitions.hex_3b.hex_8f.Def_SingularityLab_C2ProofContext_MatrixODE_TidalVanish
import Theorems.hex_cb.hex_d4.Thm_SingularityLab_MatrixODE_eq_zero_of_bump_integral
import Theorems.hex_53.hex_cb.Thm_SingularityLab_MatrixODE_integral_eq_of_support
import Theorems.hex_ce.hex_f4.Thm_SingularityLab_MatrixODE_sum_indexForm_wide_le

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}











private theorem symm_dot {B : Matrix (Fin d) (Fin d) ℝ} (hB : Bᵀ = B) (x y : Fin d → ℝ) :
    (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (B *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, dotProduct_comm]

variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}













section Regular

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}





end Regular



section PointSource

variable {S : Set ℝ} {V' : ℝ → Fin d → ℝ} {a b : ℝ}







end PointSource

end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}





private theorem contDiff_plateau : ContDiff ℝ 1 plateau := by
  unfold plateau
  have h := Real.smoothTransition.contDiff (n := 1)
  exact (h.comp (contDiff_id.add contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

private theorem differentiable_plateau : Differentiable ℝ plateau :=
  contDiff_plateau.differentiable one_ne_zero

private theorem continuous_deriv_plateau : Continuous (deriv plateau) :=
  contDiff_plateau.continuous_deriv le_rfl

private theorem plateau_nonneg (u : ℝ) : 0 ≤ plateau u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem plateau_le_one (u : ℝ) : plateau u ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private theorem plateau_eq_one {u : ℝ} (hu : |u| ≤ 1) : plateau u = 1 := by
  rw [abs_le] at hu
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le
    (by linarith), one_mul]

private theorem plateau_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : plateau u = 0 := by
  unfold plateau
  rcases le_abs'.1 hu with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show 2 - u ≤ 0 by linarith), mul_zero]

private theorem deriv_plateau_eq_zero {u : ℝ} (hu : |u| ≤ 1 ∨ 2 ≤ |u|) : deriv plateau u = 0 := by
  rcases hu with hu | hu
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun v => ?_)
    rw [plateau_eq_one hu]; exact plateau_le_one v
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => ?_)
    rw [plateau_eq_zero hu]; exact plateau_nonneg v

private theorem exists_bound_deriv_plateau : ∃ M, 0 ≤ M ∧ ∀ u, |deriv plateau u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    continuous_deriv_plateau.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : 2 ≤ |u|
  · rw [deriv_plateau_eq_zero (Or.inr hu), abs_zero]; exact le_max_right _ _
  · push Not at hu
    have := hM u (by rw [Set.mem_Icc, ← abs_le]; exact hu.le)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)





private theorem hasDerivAt_bumpAt (t₀ r t : ℝ) : HasDerivAt (bumpAt t₀ r) (bumpAt' t₀ r t) t := by
  have h1 : HasDerivAt (fun t => (t - t₀) / r) (1 / r) t :=
    ((hasDerivAt_id t).sub_const t₀).div_const r
  have := (differentiable_plateau ((t - t₀) / r)).hasDerivAt.comp t h1
  rw [show bumpAt' t₀ r t = deriv plateau ((t - t₀) / r) * (1 / r) by simp only [bumpAt']; ring]
  exact this

@[fun_prop]
private theorem continuous_bumpAt (t₀ r : ℝ) : Continuous (bumpAt t₀ r) :=
  differentiable_plateau.continuous.comp ((continuous_id.sub continuous_const).div_const r)

@[fun_prop]
private theorem continuous_bumpAt' (t₀ r : ℝ) : Continuous (bumpAt' t₀ r) :=
  (continuous_deriv_plateau.comp ((continuous_id.sub continuous_const).div_const r)).div_const r

private theorem bumpAt_eq_zero {t₀ r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ |t - t₀|) : bumpAt t₀ r t = 0 :=
  plateau_eq_zero (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith)

private theorem bumpAt'_eq_zero {t₀ r t : ℝ} (hr : 0 < r) (ht : 2 * r ≤ |t - t₀|) : bumpAt' t₀ r t = 0 := by
  simp only [bumpAt']
  rw [deriv_plateau_eq_zero (Or.inr (by rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith)),
    zero_div]

private theorem bumpAt_eq_one {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) : bumpAt t₀ r t = 1 :=
  plateau_eq_one (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith)

private theorem bumpAt'_eq_zero_of_le {t₀ r t : ℝ} (hr : 0 < r) (ht : |t - t₀| ≤ r) : bumpAt' t₀ r t = 0 := by
  simp only [bumpAt']
  rw [deriv_plateau_eq_zero (Or.inl (by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith)),
    zero_div]



private theorem hasVDerivAt_smul_const {f : ℝ → ℝ} {f' : ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (c : Fin d → ℝ) : HasVDerivAt (fun s => f s • c) (f' • c) t := fun i => by
  simpa [Pi.smul_apply, smul_eq_mul] using hf.mul_const (c i)



private theorem smul_single_dot (a b : ℝ) (i j : Fin d) :
    (a • (Pi.single i 1 : Fin d → ℝ)) ⬝ᵥ (b • Pi.single j 1) = a * b * (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
  simp [dotProduct_single]
  ring

private theorem mulVec_smul_single_dot (K : Matrix (Fin d) (Fin d) ℝ) (a b : ℝ) (i j : Fin d) :
    (K *ᵥ (a • Pi.single i 1)) ⬝ᵥ (b • Pi.single j 1) = a * b * K j i := by
  simp [Matrix.mulVec_smul, dotProduct_single]
  ring

/-- Polarisation of the index integrand (symmetric `K`). -/
private theorem indexIntegrand_add_smul {K : Matrix (Fin d) (Fin d) ℝ} (hK : Kᵀ = K)
    (x x' y y' : Fin d → ℝ) (lam : ℝ) :
    indexIntegrand K (x + lam • y) (x' + lam • y') = indexIntegrand K x x' +
      2 * lam * (x' ⬝ᵥ y' - (K *ᵥ x) ⬝ᵥ y) + lam ^ 2 * indexIntegrand K y y' := by
  have hs : (K *ᵥ y) ⬝ᵥ x = (K *ᵥ x) ⬝ᵥ y := by
    rw [symm_dot hK, dotProduct_comm]
  have hs' : y' ⬝ᵥ x' = x' ⬝ᵥ y' := dotProduct_comm _ _
  simp only [indexIntegrand, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hs, hs']
  ring








end SingularityLab.MatrixODE

end

section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral

variable {d : ℕ}



















private theorem continuous_indexIntegrand_bump {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (t₀ R : ℝ) (c : Fin d → ℝ) :
    Continuous fun t => indexIntegrand (K t) (bumpAt t₀ R t • c) (bumpAt' t₀ R t • c) := by
  unfold indexIntegrand
  refine (((continuous_bumpAt' t₀ R).smul continuous_const).dotProduct
    ((continuous_bumpAt' t₀ R).smul continuous_const)).sub ?_
  exact (hKc.matrix_mulVec ((continuous_bumpAt t₀ R).smul continuous_const)).dotProduct
    ((continuous_bumpAt t₀ R).smul continuous_const)





/-- **SG-05 A: a symmetric tidal matrix whose index forms are non-negative on every interval and
whose trace satisfies the plateau-average condition vanishes identically.**  No pointwise sign
of `tr K` is assumed. -/
private theorem __p2m_sourceProof_fabe252e44d5c052 {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hKc : Continuous K)
    (hKs : ∀ t, (K t)ᵀ = K t) (hav : PlateauAverageNonneg fun t => (K t).trace)
    (hidx : ∀ a b : ℝ, a ≤ b → ∀ V V' : ℝ → Fin d → ℝ, (∀ t ∈ Icc a b, HasVDerivAt V (V' t) t) →
      (∀ t ∈ Icc a b, ContinuousAt V' t) → V a = 0 → V b = 0 → 0 ≤ indexForm K V V' a b)
    (t₀ : ℝ) : K t₀ = 0 := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_plateau
  have hKe : ∀ i j, Continuous fun t => K t i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hKc)
  ext j i
  simp only [Matrix.zero_apply]
  set e : Fin d → Fin d → ℝ := fun k => Pi.single k 1
  set Q : ℝ → ℝ := fun R => plateauQ (fun t => (K t).trace) t₀ R
  -- the wide field `f_R e_i`
  set V : ℝ → ℝ → Fin d → ℝ := fun R t => bumpAt t₀ R t • e i
  set V' : ℝ → ℝ → Fin d → ℝ := fun R t => bumpAt' t₀ R t • e i
  have hfa : ∀ R, 0 < R → bumpAt t₀ R (t₀ - 2 * R) = 0 := fun R hR =>
    bumpAt_eq_zero hR (by rw [show t₀ - 2 * R - t₀ = -(2 * R) by ring, abs_neg,
      abs_of_pos (by linarith)])
  have hfb : ∀ R, 0 < R → bumpAt t₀ R (t₀ + 2 * R) = 0 := fun R hR =>
    bumpAt_eq_zero hR (by rw [show t₀ + 2 * R - t₀ = 2 * R by ring, abs_of_pos (by linarith)])
  -- `I(f_R e_i) ≤ Σ_k I(f_R e_k) ≤ 4dM²/R − Q(R)`
  have hwide : ∀ R, 1 ≤ R → indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R) ≤
      4 * d * M ^ 2 / R - Q R := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hnonneg : ∀ k : Fin d, 0 ≤ indexForm K (fun t => bumpAt t₀ R t • e k)
        (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) := fun k =>
      hidx _ _ (by linarith) _ _ (fun t _ => hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ R t) _)
        (fun t _ => ((continuous_bumpAt' t₀ R).smul continuous_const).continuousAt)
        (by simp [hfa R hR0]) (by simp [hfb R hR0])
    calc indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R)
        ≤ ∑ k : Fin d, indexForm K (fun t => bumpAt t₀ R t • e k)
            (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R) :=
          Finset.single_le_sum (f := fun k => indexForm K (fun t => bumpAt t₀ R t • e k)
            (fun t => bumpAt' t₀ R t • e k) (t₀ - 2 * R) (t₀ + 2 * R))
            (fun k _ => hnonneg k) (Finset.mem_univ i)
      _ ≤ _ := sum_indexForm_wide_le hKc hM t₀ hR0
  -- the narrow test: `∫ φ_δ K_{ji} = 0`
  refine eq_zero_of_bump_integral (hKe j i) fun δ hδ hδ2 => ?_
  set φ : ℝ → ℝ := bumpAt t₀ δ
  set φ' : ℝ → ℝ := bumpAt' t₀ δ
  set B : ℝ := ∫ t in (t₀ - 1)..(t₀ + 1), φ t * K t j i
  set C : ℝ := ∫ t in (t₀ - 1)..(t₀ + 1), indexIntegrand (K t) (φ t • e j) (φ' t • e j)
  have hφ0 : ∀ t, 1 ≤ |t - t₀| → φ t = 0 := fun t ht => bumpAt_eq_zero hδ (by linarith)
  have hφ'0 : ∀ t, 1 ≤ |t - t₀| → φ' t = 0 := fun t ht => bumpAt'_eq_zero hδ (by linarith)
  -- the quadratic inequality
  have hquad : ∀ R, 1 ≤ R → ∀ lam : ℝ,
      0 ≤ 4 * d * M ^ 2 / R - Q R - 2 * lam * B + lam ^ 2 * C := by
    intro R hR lam
    have hR0 : 0 < R := by linarith
    -- pointwise structure on the support of `φ`
    have hff : ∀ t, bumpAt' t₀ R t * φ' t = 0 ∧ bumpAt t₀ R t * φ t = φ t := by
      intro t
      by_cases ht : |t - t₀| < 1
      · have hle : |t - t₀| ≤ R := by linarith
        rw [bumpAt'_eq_zero_of_le hR0 hle, bumpAt_eq_one hR0 hle]; simp
      · push Not at ht
        rw [hφ'0 t ht, hφ0 t ht]; simp
    have hfa1 : 1 ≤ |t₀ - 2 * R - t₀| := by
      rw [show t₀ - 2 * R - t₀ = -(2 * R) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
    have hfb1 : 1 ≤ |t₀ + 2 * R - t₀| := by
      rw [show t₀ + 2 * R - t₀ = 2 * R by ring, abs_of_pos (by linarith)]; linarith
    set U : ℝ → Fin d → ℝ := fun t => V R t + lam • (φ t • e j)
    set U' : ℝ → Fin d → ℝ := fun t => V' R t + lam • (φ' t • e j)
    have hU := hidx (t₀ - 2 * R) (t₀ + 2 * R) (by linarith) U U'
      (fun t _ => fun k => by
        have h1 := hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ R t) (e i) k
        have h2 := hasVDerivAt_smul_const (hasDerivAt_bumpAt t₀ δ t) (e j) k
        have h3 := h1.fun_add (h2.const_mul lam)
        simpa [U, U', V, V', φ, φ', Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h3)
      (fun t _ => by
        have hc : Continuous U' := by simp only [U', V', φ']; fun_prop
        exact hc.continuousAt)
      (by simp only [U, V, φ, hfa R hR0, hφ0 _ hfa1]; simp)
      (by simp only [U, V, φ, hfb R hR0, hφ0 _ hfb1]; simp)
    have hpt : ∀ t, indexIntegrand (K t) (U t) (U' t) =
        indexIntegrand (K t) (V R t) (V' R t) + 2 * lam * (-(φ t * K t j i)) +
          lam ^ 2 * indexIntegrand (K t) (φ t • e j) (φ' t • e j) := by
      intro t
      rw [indexIntegrand_add_smul (hKs t)]
      congr 2
      obtain ⟨h1, h2⟩ := hff t
      simp only [V, V', e]
      rw [smul_single_dot, mulVec_smul_single_dot, h1, h2]
      ring
    have hcV := continuous_indexIntegrand_bump hKc t₀ R (e i)
    have hcB : Continuous fun t => φ t * K t j i := (continuous_bumpAt t₀ δ).mul (hKe j i)
    have hcC : Continuous fun t => indexIntegrand (K t) (φ t • e j) (φ' t • e j) :=
      continuous_indexIntegrand_bump hKc t₀ δ (e j)
    have hexp : indexForm K U U' (t₀ - 2 * R) (t₀ + 2 * R) =
        indexForm K (V R) (V' R) (t₀ - 2 * R) (t₀ + 2 * R) - 2 * lam * B + lam ^ 2 * C := by
      unfold indexForm
      simp_rw [hpt]
      have hA : IntervalIntegrable (fun t => indexIntegrand (K t) (V R t) (V' R t)) volume
          (t₀ - 2 * R) (t₀ + 2 * R) := hcV.intervalIntegrable _ _
      have hB' : IntervalIntegrable (fun t => 2 * lam * -(φ t * K t j i)) volume
          (t₀ - 2 * R) (t₀ + 2 * R) := (continuous_const.mul hcB.neg).intervalIntegrable _ _
      have hC' : IntervalIntegrable
          (fun t => lam ^ 2 * indexIntegrand (K t) (φ t • e j) (φ' t • e j))
          volume (t₀ - 2 * R) (t₀ + 2 * R) := (continuous_const.mul hcC).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hA.add hB') hC', intervalIntegral.integral_add hA hB',
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_neg,
        integral_eq_of_support hcB hR fun t ht => by simp [hφ0 t ht],
        integral_eq_of_support hcC hR fun t ht => by
          simp [indexIntegrand, hφ0 t ht, hφ'0 t ht]]
      ring
    have := hwide R hR
    linarith
  -- `B = 0`
  by_contra hB
  set c : ℝ := |C| + 1
  have hc : 0 < c := by positivity
  set lam : ℝ := B / (2 * c)
  set η : ℝ := 3 * B ^ 2 / (4 * c)
  have hneg : -2 * lam * B + lam ^ 2 * C ≤ -η := by
    have hC : C ≤ c := by simp only [c]; linarith [le_abs_self C]
    have hlam2 : lam ^ 2 * C ≤ lam ^ 2 * c := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    have e1 : -2 * lam * B = -(B ^ 2 / c) := by simp only [lam]; field_simp
    have e2 : lam ^ 2 * c = B ^ 2 / (4 * c) := by simp only [lam]; field_simp; ring
    have e3 : -(B ^ 2 / c) + B ^ 2 / (4 * c) = -η := by simp only [η]; field_simp; ring
    linarith
  have hη : 0 < η := by
    have : 0 < B ^ 2 := by positivity
    positivity
  -- first `ε = η/2`, then `R` beyond `R₀(ε)` and with `4dM²/R < η/2`
  obtain ⟨R₀, hR₀1, hR₀⟩ := hav t₀ (η / 2) (by linarith)
  set R : ℝ := max R₀ (4 * (4 * d * M ^ 2) / η + 1)
  have hR1 : 1 ≤ R := hR₀1.trans (le_max_left _ _)
  have hRpos : 0 < R := by linarith
  have hQ : -(η / 2) ≤ Q R := hR₀ R (le_max_left _ _)
  have hsmall : 4 * d * M ^ 2 / R < η / 2 := by
    have hnum : 0 ≤ 4 * (d : ℝ) * M ^ 2 := by positivity
    rw [div_lt_iff₀ hRpos]
    have : 4 * (4 * d * M ^ 2) / η + 1 ≤ R := le_max_right _ _
    have h2 : 4 * (4 * d * M ^ 2) ≤ (R - 1) * η := by
      rw [← div_le_iff₀ hη]; linarith
    nlinarith
  have := hquad R hR1 lam
  linarith



end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.__p2m_sourceProof_fabe252e44d5c052) := @SingularityLab.MatrixODE.__p2m_sourceProof_fabe252e44d5c052
