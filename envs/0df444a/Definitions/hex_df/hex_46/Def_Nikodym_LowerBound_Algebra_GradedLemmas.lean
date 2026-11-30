-- Prove2me | Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
-- name    : Nikodym_LowerBound_Algebra_GradedLemmas
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:10:05.75613+00:00
-- url     : https://prove2.me/theorems/df467356-fc20-47c9-acc8-5602e4290a51
-- title:
--   Graded Lemmas
-- statement:
--   Definitions and structural lemmas for Graded Lemmas, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
section RankNullity
variable {A : Type*} [CommRing A] [Algebra K A]
end RankNullity
section HomHilbert
instance instModuleFiniteHomogeneousSubmodule [Finite σ] (t : ℕ) :
    Module.Finite K (homogeneousSubmodule σ K t) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ K t)
noncomputable def homHilbert (J : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  finrank K ((homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K J).toLinearMap)
variable [Finite σ]
end HomHilbert
section Components
end Components
section Pieces
variable {A B : Ideal (MvPolynomial σ K)}
end Pieces
section IdealOfVars
end IdealOfVars
end Nikodym.LowerBound


