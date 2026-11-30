-- Prove2me | Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
-- name    : Nikodym_MultiQuadratic_Scaffold
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:07:01.092341+00:00
-- url     : https://prove2.me/theorems/2e26e464-cedb-5870-9372-941255543ac0
-- title:
--   Scaffold
-- statement:
--   Definitions and structural lemmas for Scaffold, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
set_option autoImplicit true
namespace Nikodym
open Finset
end Nikodym
namespace Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}
end
end Nikodym.MultiQuad


