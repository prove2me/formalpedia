-- Prove2me | solution 1 for Nikodym.MultiQuad.sgn_update_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:43:41.576358+00:00
-- url     : https://prove2.me/submissions/5e923809-e3cf-44d9-8a43-f8ac0b648dad

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (ε : Fin m → ℤˣ) {j : Fin m} {S : Finset (Fin m)} (hj : j ∈ S)
    (u : ℤˣ) :
    sgn (Function.update ε j u) S = (u : ℤ) * ∏ x ∈ S.erase j, (ε x : ℤ) := by
  simp only [sgn]
  rw [← mul_prod_erase S _ hj, Function.update_self]
  congr 1
  refine prod_congr rfl fun x hx ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_erase hx)]
end Nikodym.MultiQuad
