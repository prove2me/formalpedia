-- Prove2me | Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
-- name    : Development_EtaleCohomology_DivisorCycles_SepPolyProof
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:30.721408+00:00
-- url     : https://prove2.me/theorems/a58d9ecd-eaa4-5a5f-b15f-30539030c65f
-- title:
--   Sep Poly Proof
-- statement:
--   Definitions and structural lemmas for Sep Poly Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SepPolyProof.lean

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
namespace LateralTheory.DivDb.SepPolyProof
noncomputable def disc (C : Type) [Field C] (n : ℕ) : MvPolynomial (Fin n × Fin n) C :=
  resultant (charpoly.univ C (Fin n)) (derivative (charpoly.univ C (Fin n))) n (n - 1)
end LateralTheory.DivDb.SepPolyProof
namespace LateralTheory.DivDb
end LateralTheory.DivDb


