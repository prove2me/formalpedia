-- Prove2me | Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleInvariantPairing
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleInvariantPairing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T14:12:14.780188+00:00
-- url     : https://prove2.me/theorems/c11689d4-11d6-5cb6-8f1d-2a5fea052865
-- title:
--   Weight Module Invariant Pairing
-- statement:
--   Definitions and structural lemmas for Weight Module Invariant Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleInvariantPairing.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuousStatement
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjectiveDetPowMulDualWeyl
import Definitions.hex_ed.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylInvariantPairingStatement
import Definitions.hex_dc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorProductNondegeneratePairingStatement
import Definitions.hex_40.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleTensorCoefficientUniversal
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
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
noncomputable section
namespace GlobalTheory.AutPairing
end GlobalTheory.AutPairing
end


