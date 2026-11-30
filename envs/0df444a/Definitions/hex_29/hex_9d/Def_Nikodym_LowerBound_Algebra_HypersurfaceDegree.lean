-- Prove2me | Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
-- name    : Nikodym_LowerBound_Algebra_HypersurfaceDegree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:26:28.879549+00:00
-- url     : https://prove2.me/theorems/299d3a3d-d846-4fed-b13a-74d3ac076c74
-- title:
--   Hypersurface Degree
-- statement:
--   Definitions and structural lemmas for Hypersurface Degree, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HypersurfaceDegree.lean

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]
end Nikodym.LowerBound


