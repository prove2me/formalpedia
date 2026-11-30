-- Prove2me | Definitions.hex_cc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90BaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_Hilbert90BaseChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:44.59021+00:00
-- url     : https://prove2.me/theorems/cc35711d-b215-5111-b55d-116fad6800aa
-- title:
--   Hilbert90 Base Change
-- statement:
--   Definitions and structural lemmas for Hilbert90 Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/Hilbert90BaseChange.lean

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


