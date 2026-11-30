-- Prove2me | Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
-- name    : Nikodym_MultiQuadratic_Basis
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:50:51.351239+00:00
-- url     : https://prove2.me/theorems/5b1903f8-8023-5a85-8ae7-4752d3cc945b
-- title:
--   Basis
-- statement:
--   Definitions and structural lemmas for Basis, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_a4.hex_ad.Thm_Nikodym_MultiQuad_emb_mono
import Theorems.hex_3e.hex_11.Thm_Nikodym_MultiQuad_linearIndependent_sqrt_prod_int
import Theorems.hex_7a.hex_3f.Thm_Nikodym_MultiQuad_mono_span
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


set_option autoImplicit true
open Finset
open scoped symmDiff
namespace Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
theorem linearIndependent_mono (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : LinearIndependent ℤ (mono r) := by
  refine LinearIndependent.of_comp (emb r 1).toAddMonoidHom.toIntLinearMap ?_
  have h : (⇑(emb r 1).toAddMonoidHom.toIntLinearMap ∘ mono r) =
      fun S : Finset (Fin m) ↦ Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by
    funext S
    simp [emb_mono]
  rw [h]
  exact linearIndependent_sqrt_prod_int hr1 hsq hcop
def monoBasis (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    Module.Basis (Finset (Fin m)) ℤ (Order r) :=
  Module.Basis.mk (linearIndependent_mono hr1 hsq hcop) (mono_span r).ge
end
end Nikodym.MultiQuad


