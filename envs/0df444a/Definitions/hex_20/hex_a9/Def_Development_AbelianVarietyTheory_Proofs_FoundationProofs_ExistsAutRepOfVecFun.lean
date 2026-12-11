-- Prove2me | Definitions.hex_20.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutRepOfVecFun
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutRepOfVecFun
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:28:19.536041+00:00
-- url     : https://prove2.me/theorems/20a983ab-bf0b-524a-95a6-78b0ca0a6dea
-- title:
--   Exists Aut Rep Of Vec Fun
-- statement:
--   Definitions and structural lemmas for Exists Aut Rep Of Vec Fun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAutRepOfVecFun.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_f0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuousStatement
import Definitions.hex_fb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairingStatement
import Definitions.hex_5b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleInvariantPairingStatement
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanRhoKInfU
import Definitions.hex_4d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepWeightEmbeddingStatement
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AutRec
end GlobalTheory.AutRec
end


