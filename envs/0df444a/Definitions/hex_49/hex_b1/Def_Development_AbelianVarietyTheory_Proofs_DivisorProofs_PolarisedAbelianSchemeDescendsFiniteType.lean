-- Prove2me | Definitions.hex_49.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianSchemeDescendsFiniteType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianSchemeDescendsFiniteType
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:40.097293+00:00
-- url     : https://prove2.me/theorems/49b18ece-03f2-5ba4-8810-9134d898b17a
-- title:
--   Polarised Abelian Scheme Descends Finite Type
-- statement:
--   Definitions and structural lemmas for Polarised Abelian Scheme Descends Finite Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedAbelianSchemeDescendsFiniteType.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_87.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegPreDataDescends
import Definitions.hex_d8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleSpreadSubring
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PolModel
open GlobalTheory.SiegApprox GlobalTheory.SiegelDescent ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison
end GlobalTheory.PolModel


