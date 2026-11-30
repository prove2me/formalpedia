-- Prove2me | Definitions.hex_d4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImage
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasFiniteAdelicDoubleCosetsOfBlockDiagPartImage
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:35:28.216375+00:00
-- url     : https://prove2.me/theorems/d4e5234c-0b14-4eee-83c6-00cb78fffbc6
-- title:
--   Has Finite Adelic Double Cosets Of Block Diag Part Image
-- statement:
--   Definitions and structural lemmas for Has Finite Adelic Double Cosets Of Block Diag Part Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/HasFiniteAdelicDoubleCosetsOfBlockDiagPartImage.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_ca.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatMemRatZariskiClosurePointsStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BlockDiagPartOfRatIdempotentOneAndMulOfTriangulaStatement
import Definitions.hex_97.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalRational
import Definitions.hex_55.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteIntegralCosetsOfBoundedDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.ClassFin


