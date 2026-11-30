-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.ip_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:02:19.083632+00:00
-- url     : https://prove2.me/submissions/d2265ab9-c145-4f58-b852-1a095f453ff3

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily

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
variable (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
theorem _root_.solution (x y : Fin g → ℂ) : ‖R.ip x y‖ ^ 2 ≤ (R.ip x x).re * (R.ip y y).re := by
  letI : NormedAddCommGroup (TanSp R) := (core R).toNormedAddCommGroup
  letI : InnerProductSpace ℂ (TanSp R) := InnerProductSpace.ofCore (core R).toCore
  have h1 : ‖(inner ℂ (show TanSp R from x) (show TanSp R from y) : ℂ)‖ ≤ _ := norm_inner_le_norm _ _
  have h2 : (R.ip x x).re = ‖(show TanSp R from x)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (show TanSp R from x)
  have h3 : (R.ip y y).re = ‖(show TanSp R from y)‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (show TanSp R from y)
  have h4 : R.ip x y = (inner ℂ (show TanSp R from x) (show TanSp R from y) : ℂ) := rfl
  rw [h2, h3, h4, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
