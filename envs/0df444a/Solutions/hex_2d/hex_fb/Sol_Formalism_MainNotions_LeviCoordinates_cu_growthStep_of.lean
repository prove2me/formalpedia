-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_growthStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:42.657431+00:00
-- url     : https://prove2.me/submissions/3b653411-2bfa-4fb8-8c1b-681e069e8a85

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_48.hex_c0.Thm_Formalism_MainNotions_LeviCoordinates_cu_one_le_Kc
import Theorems.hex_30.hex_2a.Thm_Formalism_MainNotions_LeviCoordinates_cu_absS_le
import Theorems.hex_0b.hex_97.Thm_Formalism_MainNotions_LeviCoordinates_cu_range_le_kernel
import Theorems.hex_7d.hex_61.Thm_Formalism_MainNotions_LeviCoordinates_cu_inv_rep
import Theorems.hex_b9.hex_fb.Thm_Formalism_MainNotions_LeviCoordinates_cu_Act_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2b.hex_39.Thm_Formalism_MainNotions_BridgeLemma_CData_e_one_nonneg
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
    (h1 : X.GapAboveThreeHalvesPower) (hE : X.LowProj)
    (hr : ∀ v, 1 ≤ q0At X.I v → 16 * (2 * (X.I.n : ℝ) ^ 2) * Real.sqrt (2 * (q0At X.I v : ℝ)) ≤ X.h)
    (hn : 1 ≤ X.I.n) (hS : cu.SizeStep X) (hN : cu.NullStep X) (hK : X.KernelDiag) (hF : cu.FinStep X) :
    cu.GrowthStep X := by
  intro T hT hP Fv hFv W hW ν hν
  obtain ⟨τ, hτ0, hτinv, hcnt, hlip, hlow⟩ := hS
  have := hF T hT hP
  have hfin := hν.1
  obtain ⟨hq, -⟩ := X.qq_spec hX
  have hp : X.I.IsPosType X.e := hX.1.2.2.2.2.2.2.1.2.2.2.1
  set k0 : ℝ := fdegAll X.I X.σ X.w * (X.e 1).re with hk0
  have hk0n : 0 ≤ k0 := mul_nonneg X.fdegAll_nonneg (X.e_one_nonneg hp)
  set Bc : ℝ := 2 * (X.I.n : ℝ) ^ 2 with hBc
  have hBc0 : 0 < Bc := by
    have : (1 : ℝ) ≤ (X.I.n : ℝ) := by exact_mod_cast hn
    positivity
  set M : ℝ := ∫ z, ‖(Fv : X.I.GA → ℂ) z‖ ^ 2 ∂X.μ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun z => by positivity
  have hKc0 : 0 ≤ cu_Kc X Bc := le_trans zero_le_one (cu_one_le_Kc X hBc0)
  have hAct0 : ∀ t : ℝ, 0 < t → 0 ≤ cu.Act X t := fun t ht => by unfold cu.Act; positivity

  have hb : ∀ᵐ y ∂X.μ, ‖(Fv : X.I.GA → ℂ) y‖ ^ 2 ≤ M * (k0 * (cu.Act X (τ y) * cu_Kc X Bc)) := by
    filter_upwards [cu_range_le_kernel X hK T hT hP Fv hFv] with y hy
    refine le_trans hy.2 (mul_le_mul_of_nonneg_left ?_ hM0)
    have h2 : ‖X.kerD y‖ₑ ≤ ENNReal.ofReal (k0 * (cu.Act X (τ y) * cu_Kc X Bc)) :=
      le_trans enorm_tsum_le_tsum_enorm
        (cu_absS_le X D hdec hX h1 hE hq (hAct0 _ (hτ0 y)) hBc0
          (fun hq1 => by
            obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace X.I.F))
            have := hr v (by rw [hq v]; exact hq1)
            rwa [hq v] at this) (hcnt y))
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk0n (mul_nonneg (hAct0 _ (hτ0 y)) hKc0))] at h2
    exact le_trans (Complex.re_le_norm _) h2
  have hZ : X.μ {y | ¬ ‖(Fv : X.I.GA → ℂ) y‖ ^ 2 ≤ M * (k0 * (cu.Act X (τ y) * cu_Kc X Bc))} = 0 := ae_iff.1 hb
  filter_upwards [hN _ hZ ν hfin] with x hx
  obtain ⟨c, hc0, hc⟩ := hlow W hW x
  refine ⟨Real.sqrt (M * (k0 * (cu.Act X c * cu_Kc X Bc))), ?_⟩
  have hmem : ∀ᵐ p ∂(ν.prod (cu_mu X)), p.1 ∈ X.I.NA W := by
    have h3 : ∀ᵐ m ∂ν, m ∈ X.I.NA W := by
      rw [ae_iff]
      exact hν.2.2.1
    exact Measure.quasiMeasurePreserving_fst.ae h3
  filter_upwards [hx, hmem] with p hp1 hp2 hφ
  set S : ℝ := ∑ v, cartanDistance (X.I.ε v) (p.2.1 v) with hSdef
  have hz : ‖(Fv : X.I.GA → ℂ) (X.I.rep X.fund (p.1 * x * p.2))‖ ^ 2 ≤
      M * (k0 * (cu.Act X (τ (X.I.rep X.fund (p.1 * x * p.2))) * cu_Kc X Bc)) := by
    by_contra hcon
    exact hp1 hcon
  rw [cu_inv_rep X τ hτinv] at hz
  have ht : c * Real.exp (-(1 / (X.I.f : ℝ)) * S) ≤ τ (p.1 * x * p.2) :=
    le_trans (mul_le_mul_of_nonneg_right (hc _ hp2) (Real.exp_pos _).le) (hlip _ _ hφ)
  have hA := cu_Act_le X hc0 ht
  have hw : cu_wt X Bc p.2 = Real.exp (Bc * S) := rfl
  have hfin2 : ‖X.I.ext Fv (p.1 * x * p.2)‖ ^ 2 ≤
      (Real.sqrt (M * (k0 * (cu.Act X c * cu_Kc X Bc))) * cu_wt X Bc p.2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM0 (mul_nonneg hk0n (mul_nonneg (hAct0 _ hc0) hKc0))), hw]
    refine le_trans hz ?_
    calc M * (k0 * (cu.Act X (τ (p.1 * x * p.2)) * cu_Kc X Bc))
        ≤ M * (k0 * ((cu.Act X c * Real.exp (Bc * S) ^ 2) * cu_Kc X Bc)) := by gcongr
      _ = M * (k0 * (cu.Act X c * cu_Kc X Bc)) * Real.exp (Bc * S) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hfin2 (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).2
end Formalism.MainNotions.LeviCoordinates
