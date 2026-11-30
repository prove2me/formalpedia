-- Prove2me | Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
-- name    : Nikodym_LowerBound_Jets_LowerBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:38:15.583398+00:00
-- url     : https://prove2.me/theorems/d52f94b5-832f-5581-8421-261171306229
-- title:
--   Lower Bound
-- statement:
--   Definitions and structural lemmas for Lower Bound, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
section Injectivity
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
end Injectivity
section Origin
end Origin
section Translate
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K)
end Translate
end Nikodym.LowerBound


