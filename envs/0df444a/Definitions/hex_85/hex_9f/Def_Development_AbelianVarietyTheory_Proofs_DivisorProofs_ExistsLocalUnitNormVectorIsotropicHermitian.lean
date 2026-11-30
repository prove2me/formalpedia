-- Prove2me | Definitions.hex_85.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitNormVectorIsotropicHermitian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitNormVectorIsotropicHermitian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:08:36.646982+00:00
-- url     : https://prove2.me/theorems/859f4f9e-69ea-5cc0-bfcd-8215b60d085c
-- title:
--   Exists Local Unit Norm Vector Isotropic Hermitian
-- statement:
--   Definitions and structural lemmas for Exists Local Unit Norm Vector Isotropic Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitNormVectorIsotropicHermitian.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_30.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCMIsFieldOrNormSurjectiveStatement
import Definitions.hex_f5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonHermitianGramDetTwoVectorsNeStatement
import Definitions.hex_05.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitNormGramDetPairFieldCaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.PlaneNorm
open scoped TensorProduct
namespace GlobalTheory.PlaneNorm
end GlobalTheory.PlaneNorm


