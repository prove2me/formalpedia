-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.form_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:56.960442+00:00
-- url     : https://prove2.me/submissions/23e30a18-7790-4ac5-8960-91d184fbaf00

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
import Theorems.hex_3b.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_ip_cs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {K : Type} {J : K → Type} {Ψ : Type}
variable {T : Set ((Σ k, J k) → ℂ)} {R : ((Σ k, J k) → ℂ) → RiemLat E g Λ} {w : (Σ k, J k) → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
theorem _root_.solution (R : RiemLat E g Λ) (v v' : Λ) :
    ((R.form v v' : ℤ) : ℝ) ^ 2 ≤ R.normSq v * R.normSq v' := by
  have h := R.im v v'
  have cs := ip_cs R (R.P v') (R.P v)
  have e : R.P v ⬝ᵥ R.Hm *ᵥ star (R.P v') = R.ip (R.P v') (R.P v) := rfl
  rw [e] at h
  rw [← h]
  have h2 : (R.ip (R.P v') (R.P v)).im ^ 2 ≤ ‖R.ip (R.P v') (R.P v)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (R.ip (R.P v') (R.P v)).re]
  have e2 : R.normSq v * R.normSq v' = (R.ip (R.P v') (R.P v')).re * (R.ip (R.P v) (R.P v)).re := mul_comm _ _
  rw [e2]
  exact h2.trans cs
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
