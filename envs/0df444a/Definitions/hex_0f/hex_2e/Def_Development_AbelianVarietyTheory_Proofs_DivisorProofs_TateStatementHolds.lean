-- Prove2me | Definitions.hex_0f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHolds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateStatementHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:39:29.275985+00:00
-- url     : https://prove2.me/theorems/0f2e006a-4752-576a-982a-2bf19f388bc5
-- title:
--   Tate Statement Holds
-- statement:
--   Definitions and structural lemmas for Tate Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateStatementHolds.lean

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_91.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLevelPowerStatement
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateModuleOfEvaluationsStatement
import Definitions.hex_83.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLatticeSpansStatement
import Definitions.hex_ce.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingUnitScalarStatement
import Definitions.hex_31.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDataTateSpanStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
namespace GlobalTheory.FlatModel
end GlobalTheory.FlatModel


