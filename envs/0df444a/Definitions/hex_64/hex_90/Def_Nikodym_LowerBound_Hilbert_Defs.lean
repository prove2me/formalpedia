-- Prove2me | Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
-- name    : Nikodym_LowerBound_Hilbert_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:38:44.141137+00:00
-- url     : https://prove2.me/theorems/6490835b-8353-5ff6-8557-b9081ee1a873
-- title:
--   Defs
-- statement:
--   Definitions and structural lemmas for Defs, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
noncomputable def restrictionSpace (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    Submodule K (MvPolynomial (Fin d) K ⧸ I) :=
  (restrictTotalDegree (Fin d) K t).map (Ideal.Quotient.mkₐ K I).toLinearMap
noncomputable def hilbert (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) : ℕ :=
  Module.finrank K (restrictionSpace I t)
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
instance instModuleFiniteRestrictionSpace (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    Module.Finite K (restrictionSpace I t) :=
  inferInstanceAs (Module.Finite K
    ((restrictTotalDegree (Fin d) K t).map (Ideal.Quotient.mkₐ K I).toLinearMap))
end Nikodym.LowerBound


