-- Prove2me | Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
-- name    : Development_EtaleCohomology_DivisorCycles_ChainPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:38.318618+00:00
-- url     : https://prove2.me/theorems/075005fd-2f09-4db4-b9c4-5c142d6ba18b
-- title:
--   Chain Pf
-- statement:
--   Definitions and structural lemmas for Chain Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ChainPf.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
namespace LateralTheory.DivDb.ChainPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N M : ℕ}
noncomputable def lin (φ : Mat C N →ₗ[C] Mat C M) (q : Fin M × Fin M) : MP C N :=
  ∑ r : Fin N × Fin N, MvPolynomial.C (φ (Matrix.single r.1 r.2 1) q.1 q.2) * X r
end LateralTheory.DivDb.ChainPf


