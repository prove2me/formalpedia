-- Prove2me | Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
-- name    : Nikodym_LowerBound_Algebra_NormalizationSetting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:31:11.127054+00:00
-- url     : https://prove2.me/theorems/a72afc25-3443-5166-b37f-cecd7263650b
-- title:
--   Normalization Setting
-- statement:
--   Definitions and structural lemmas for Normalization Setting, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/NormalizationSetting.lean

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
namespace Nikodym.LowerBound
variable {K : Type*} [Field K] {n : ℕ}
def IsHomogeneousElem (J : Ideal (MvPolynomial (Fin n) K)) (r : MvPolynomial (Fin n) K ⧸ J)
    (e : ℕ) : Prop :=
  ∃ G : MvPolynomial (Fin n) K, G.IsHomogeneous e ∧ Ideal.Quotient.mk J G = r
end Nikodym.LowerBound


