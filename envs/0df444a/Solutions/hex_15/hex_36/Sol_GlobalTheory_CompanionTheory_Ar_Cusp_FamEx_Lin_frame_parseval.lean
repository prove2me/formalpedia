-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.frame_parseval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:03:46.355355+00:00
-- url     : https://prove2.me/submissions/bc682c04-246a-45d5-baed-8f48592c231a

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
theorem _root_.solution {s : 𝓞 E →+* ℂ} {m : ℕ} (h : Module.finrank ℂ (eigSp R.B s) = m)
    {x y : Fin g → ℂ} (hx : x ∈ eigSp R.B s) (hy : y ∈ eigSp R.B s) :
    ∑ c, starRingEnd ℂ (R.ip (frame R s m c) x) * R.ip (frame R s m c) y = R.ip x y := by
  rw [frame, dif_pos h]
  exact (exists_frame R _ m h).choose_spec.2 x hx y hy
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
