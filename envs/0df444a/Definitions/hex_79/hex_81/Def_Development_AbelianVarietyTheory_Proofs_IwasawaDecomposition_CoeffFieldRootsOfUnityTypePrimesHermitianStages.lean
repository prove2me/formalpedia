-- Prove2me | Definitions.hex_79.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffFieldRootsOfUnityTypePrimesHermitianStages
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffFieldRootsOfUnityTypePrimesHermitianStages
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:43:59.102388+00:00
-- url     : https://prove2.me/theorems/7981f100-7770-587e-886f-c25abfa07cff
-- title:
--   Coeff Field Roots Of Unity Type Primes Hermitian Stages
-- statement:
--   Definitions and structural lemmas for Coeff Field Roots Of Unity Type Primes Hermitian Stages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffFieldRootsOfUnityTypePrimesHermitianStages.lean

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TrueColumnTupleTrivialEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Core.Cls
end GlobalTheory.Core.Cls


