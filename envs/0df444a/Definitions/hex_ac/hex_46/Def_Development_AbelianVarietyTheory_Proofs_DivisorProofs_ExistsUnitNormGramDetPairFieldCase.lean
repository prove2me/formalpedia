-- Prove2me | Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitNormGramDetPairFieldCase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitNormGramDetPairFieldCase
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:48:21.19177+00:00
-- url     : https://prove2.me/theorems/ac462f7a-eb0f-5217-9d39-82f272fb3bda
-- title:
--   Exists Unit Norm Gram Det Pair Field Case
-- statement:
--   Definitions and structural lemmas for Exists Unit Norm Gram Det Pair Field Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitNormGramDetPairFieldCase.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitNormOne
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicBasisNonorthogonalTwoVectors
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
noncomputable section
namespace GlobalTheory.PlaneNorm.FieldCase
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E] (K : Type) [Field K] [Algebra F K]
end Alg
end GlobalTheory.PlaneNorm.FieldCase


