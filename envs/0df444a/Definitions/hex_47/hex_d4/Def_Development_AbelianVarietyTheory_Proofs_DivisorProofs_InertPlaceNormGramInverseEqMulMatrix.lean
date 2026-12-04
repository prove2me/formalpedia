-- Prove2me | Definitions.hex_47.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceNormGramInverseEqMulMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceNormGramInverseEqMulMatrix
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:45:26.222561+00:00
-- url     : https://prove2.me/theorems/47d488a3-ee24-5d4d-b191-db7978279f12
-- title:
--   Inert Place Norm Gram Inverse Eq Mul Matrix
-- statement:
--   Definitions and structural lemmas for Inert Place Norm Gram Inverse Eq Mul Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceNormGramInverseEqMulMatrix.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDetUnitAndTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
namespace GlobalTheory.TwLat
end GlobalTheory.TwLat


