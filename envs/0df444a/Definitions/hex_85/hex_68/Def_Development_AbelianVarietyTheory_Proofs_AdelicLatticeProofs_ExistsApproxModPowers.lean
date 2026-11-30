-- Prove2me | Definitions.hex_85.hex_68.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowers
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsApproxModPowers
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:57.95778+00:00
-- url     : https://prove2.me/theorems/8568c30c-391d-4279-8d56-a21a65b86441
-- title:
--   Exists Approx Mod Powers
-- statement:
--   Definitions and structural lemmas for Exists Approx Mod Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsApproxModPowers.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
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


