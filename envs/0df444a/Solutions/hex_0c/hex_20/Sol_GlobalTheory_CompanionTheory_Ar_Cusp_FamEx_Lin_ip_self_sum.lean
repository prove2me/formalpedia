-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin.ip_self_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:23:40.76891+00:00
-- url     : https://prove2.me/submissions/73e95ab8-8932-44ec-b435-5dc6e25cf892

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
import Theorems.hex_eb.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_ip_sum_left
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_ip_eig
import Theorems.hex_ea.hex_dd.Thm_GlobalTheory_CompanionTheory_Relay_riemann_lattice_eigen_projection
import Theorems.hex_9b.hex_07.Thm_GlobalTheory_T_riemann_lattice_eigen_projection
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left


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
theorem _root_.solution (x : Fin g → ℂ) :
    R.ip x x = ∑ s : E →+* ℂ, R.ip (eigComp R.B (s.comp (algebraMap (𝓞 E) E)) x)
      (eigComp R.B (s.comp (algebraMap (𝓞 E) E)) x) := by
  obtain ⟨-, -, h3, h4, -⟩ := GlobalTheory.T.riemann_lattice_eigen_projection E g Λ Unit R
  calc R.ip x x = R.ip (∑ s : E →+* ℂ, eigComp R.B (s.comp (algebraMap (𝓞 E) E)) x) x := by rw [h4]
    _ = ∑ s : E →+* ℂ, R.ip (eigComp R.B (s.comp (algebraMap (𝓞 E) E)) x) x := ip_sum_left R _ _ _
    _ = _ := Finset.sum_congr rfl fun s _ => ip_eig R s ((h3 _).1 x) x
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
