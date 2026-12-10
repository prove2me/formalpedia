-- Prove2me | Definitions.hex_c5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSqMulPowLeProdBilinFormLatticeBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSqMulPowLeProdBilinFormLatticeBasis
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T14:41:54.194038+00:00
-- url     : https://prove2.me/theorems/c5468745-be0a-5f77-824a-5995ef7a5cf4
-- title:
--   Det Sq Mul Pow Le Prod Bilin Form Lattice Basis
-- statement:
--   Definitions and structural lemmas for Det Sq Mul Pow Le Prod Bilin Form Lattice Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSqMulPowLeProdBilinFormLatticeBasis.lean

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosSemidefRealDetLeProdDiagStatement
import Definitions.hex_31.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MinkowskiDetBoundGramOfDetNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
namespace GlobalTheory.LatIndex
open Matrix
end GlobalTheory.LatIndex


