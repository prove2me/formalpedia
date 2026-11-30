-- Prove2me | Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisPlacesTransitive
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisPlacesTransitive
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:36.54433+00:00
-- url     : https://prove2.me/theorems/a2d7402d-64dd-541e-9cf7-b9bfb68c5336
-- title:
--   Galois Places Transitive
-- statement:
--   Definitions and structural lemmas for Galois Places Transitive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisPlacesTransitive.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct Pointwise
namespace GlobalTheory.CNorm
end GlobalTheory.CNorm


