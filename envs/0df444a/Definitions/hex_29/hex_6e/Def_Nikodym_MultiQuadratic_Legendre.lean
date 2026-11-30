-- Prove2me | Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
-- name    : Nikodym_MultiQuadratic_Legendre
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:25:32.633644+00:00
-- url     : https://prove2.me/theorems/296e8796-6cfb-55f3-bdd4-b878df8c4b28
-- title:
--   Legendre
-- statement:
--   Definitions and structural lemmas for Legendre, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Legendre.lean

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


set_option autoImplicit true
open MvPolynomial
namespace Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
def reduce (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) : Order r →+* F :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom F) s)
    (eval₂Hom_eq_zero_of_mem_relIdeal r (Int.castRingHom F) s fun j => by
      simpa using hs j)
end
end Nikodym.MultiQuad


