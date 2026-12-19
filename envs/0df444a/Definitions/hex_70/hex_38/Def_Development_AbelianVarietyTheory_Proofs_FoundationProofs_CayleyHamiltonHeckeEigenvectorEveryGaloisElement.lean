-- Prove2me | Definitions.hex_70.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CayleyHamiltonHeckeEigenvectorEveryGaloisElement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CayleyHamiltonHeckeEigenvectorEveryGaloisElement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T16:08:06.305476+00:00
-- url     : https://prove2.me/theorems/70387553-9040-5fb1-af9b-6ab7d2b5ab66
-- title:
--   Cayley Hamilton Hecke Eigenvector Every Galois Element
-- statement:
--   Definitions and structural lemmas for Cayley Hamilton Hecke Eigenvector Every Galois Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CayleyHamiltonHeckeEigenvectorEveryGaloisElement.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_9c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommGaloisActionModularTowerStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Definitions.hex_5c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraFrobeniusQuadraticModPrimePowStatement
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixingMulFrobAt
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRelationOfFrobApprox
import Definitions.hex_58.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
namespace GlobalTheory.CayleyHamiltonSmallCoefficients
end GlobalTheory.CayleyHamiltonSmallCoefficients
namespace GlobalTheory
end GlobalTheory


