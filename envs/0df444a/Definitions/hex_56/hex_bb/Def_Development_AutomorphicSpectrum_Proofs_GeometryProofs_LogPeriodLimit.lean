-- Prove2me | Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:47:03.691493+00:00
-- url     : https://prove2.me/theorems/56bb9740-917e-51dd-8a65-d2cb6c21a956
-- title:
--   Log Period Limit
-- statement:
--   Definitions and structural lemmas for Log Period Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodLimit.lean

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_49.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ImLowerOnKernel
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Definitions.hex_42.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasisStatement
import Definitions.hex_5e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBoundStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.RiemannLimit
open GroundTheory.Heights₂.Heights.Regular
def cst {g : ℕ} (u : Fin g → ℤ) : Fin g → ℂ := fun k => (u k : ℂ)
section Coords
variable {g : ℕ} {Λ : Type} [AddCommGroup Λ] (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
noncomputable def uCo : Λ →ₗ[ℤ] (Fin g → ℤ) := LinearMap.pi fun i => bas.coord (.inl i)
noncomputable def vCo : Λ →ₗ[ℤ] (Fin g → ℤ) := LinearMap.pi fun i => bas.coord (.inr i)
noncomputable def mk (u v : Fin g → ℤ) : Λ :=
  ∑ i, u i • bas (.inl i) + ∑ j, v j • bas (.inr j)
end Coords
section
variable {g : ℕ}
end
end GlobalTheory.CompanionTheory.Ar.RiemannLimit


