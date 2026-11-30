-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.decomp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:07:18.982883+00:00
-- url     : https://prove2.me/submissions/2f5a82f6-bddf-4642-800a-e0bc2b3636c7

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_99.hex_f2.Thm_PositivityTheory_Rg_Ming_GermX_volM_ballM_eq
import Theorems.hex_83.hex_29.Thm_PositivityTheory_Rg_Ming_GermX_integral_ind
import Theorems.hex_41.hex_46.Thm_PositivityTheory_Rg_Ming_GermX_integrable_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution (ν : Measure k) (hν : IsUnitVol ν) {n r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (B : SB (Matrix (Fin n) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V) (w : W)
    (I : kˣ → Matrix (Fin n) (Fin r) k → SB (Matrix (Fin n) (Fin r) k))
    (hI : ∀ c x, (I c x).1 = (ballM c x).indicator (fun _ => (1 : ℂ)))
    (c' : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) (R : Set (Matrix (Fin n) (Fin r) k))
    (hA : ∀ x ∈ R, B (I c' x) w = B (I c' x₀) w)
    (Ψ : SB (Matrix (Fin n) (Fin r) k)) (S : Finset (Matrix (Fin n) (Fin r) k)) (hS : ∀ x ∈ S, x ∈ R)
    (hsum : Ψ.1 = ∑ x ∈ S, Ψ.1 x • (ballM c' x).indicator (fun _ => (1 : ℂ))) :
    (((volM ν (Fin n) (Fin r) (ballM c' x₀)).toReal : ℂ)) • B Ψ w = (∫ y, Ψ.1 y ∂volM ν (Fin n) (Fin r)) • B (I c' x₀) w := by
  haveI := hν.1
  have hΨ : Ψ = ∑ x ∈ S, Ψ.1 x • I c' x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Submodule.coe_smul, hI]
  have hB : B Ψ w = (∑ x ∈ S, Ψ.1 x) • B (I c' x₀) w := by
    conv_lhs => rw [hΨ]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul, LinearMap.smul_apply, hA x (hS x hx)]
  have hfun : ∀ y, Ψ.1 y = ∑ x ∈ S, Ψ.1 x • (ballM c' x).indicator (fun _ => (1 : ℂ)) y := by
    intro y
    conv_lhs => rw [hsum]
    simp only [Finset.sum_apply, Pi.smul_apply]
  have hint : ∫ y, Ψ.1 y ∂volM ν (Fin n) (Fin r) =
      (∑ x ∈ S, Ψ.1 x) * ((volM ν (Fin n) (Fin r) (ballM c' x₀)).toReal : ℂ) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
      integral_finset_sum S (f := fun x a => Ψ.1 x • (ballM c' x).indicator (fun _ => (1 : ℂ)) a)
        (fun x _ => (integrable_ind ν hν c' x).smul (Ψ.1 x)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul, integral_ind, volM_ballM_eq ν hν c' x x₀, smul_eq_mul]
  rw [hB, hint, smul_smul, mul_comm (∑ x ∈ S, Ψ.1 x)]
end PositivityTheory.Rg.Ming.GermX
