-- Prove2me | Definitions.hex_92.hex_69.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorExistsOfGaloisFixed
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorExistsOfGaloisFixed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:07:39.923821+00:00
-- url     : https://prove2.me/theorems/9269d7cf-58bc-4e04-bfa2-5c83b5a9b1ea
-- title:
--   Tensor Exists Of Galois Fixed
-- statement:
--   Definitions and structural lemmas for Tensor Exists Of Galois Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorExistsOfGaloisFixed.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
namespace GlobalTheory.CNorm
end GlobalTheory.CNorm


