-- Prove2me | Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetIntegralOfDefinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:01:48.626071+00:00
-- url     : https://prove2.me/theorems/348af112-6b9c-5ac4-bda5-e886ac2a9b1c
-- title:
--   Exists Finset Integral Of Definite
-- statement:
--   Definitions and structural lemmas for Exists Finset Integral Of Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetIntegralOfDefinite.lean

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_8a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericFrameIntegralOffFinitelyManyFunctions
import Definitions.hex_01.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsModelChartGenericPointComponent
import Definitions.hex_c2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGlobalModelGoodLevelAllPrimes
import Definitions.hex_a4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfFramedPointOverIntegral
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapsClosed
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.Frames GlobalTheory.AllWt
noncomputable section
namespace GlobalTheory.FlatLine.Spread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
def Spreads {R : Type} [Field R] [Algebra c.F R] (y : FrPt Xo c R) : Prop :=
  ∃ S : Finset R, (∀ s ∈ S, s ≠ 0) ∧ ∀ (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra
    ∀ ψ : R →ₐ[c.F] T.Fr, (∀ s ∈ S, vV T.V (ψ s) = 0) → ∀ z : FrPt Xo c T.Fr, FrMap ψ y z → Integral T io z
end GlobalTheory.FlatLine.Spread
namespace GlobalTheory.FlatLine
end GlobalTheory.FlatLine


