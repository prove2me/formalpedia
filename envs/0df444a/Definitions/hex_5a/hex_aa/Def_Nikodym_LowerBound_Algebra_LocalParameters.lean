-- Prove2me | Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
-- name    : Nikodym_LowerBound_Algebra_LocalParameters
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:33:11.457045+00:00
-- url     : https://prove2.me/theorems/5aaa15ef-3a4c-49a4-80f9-d6f88b486823
-- title:
--   Local Parameters
-- statement:
--   Definitions and structural lemmas for Local Parameters, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
section IdealOfVars
end IdealOfVars
section TangentIdeal
noncomputable def tangentIdeal (I : Ideal (MvPolynomial (Fin d) K)) :
    Ideal (MvPolynomial (Fin d) K) :=
  Ideal.span {F | ∃ n : ℕ, F.IsHomogeneous n ∧ F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1)}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
end TangentIdeal
section LocalParameters
end LocalParameters
end Nikodym.LowerBound


