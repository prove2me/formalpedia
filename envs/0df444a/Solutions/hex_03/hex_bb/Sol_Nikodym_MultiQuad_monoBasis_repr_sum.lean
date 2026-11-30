-- Prove2me | solution 1 for Nikodym.MultiQuad.monoBasis_repr_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:25:31.401346+00:00
-- url     : https://prove2.me/submissions/d873d1a8-c584-44cc-b9a7-cca97faa2766

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.monoBasis_apply

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∑ S, ((monoBasis hr1 hsq hcop).repr x S : Order r) * mono r S = x := by
  have h := (monoBasis hr1 hsq hcop).sum_repr x
  simpa [zsmul_eq_mul] using h
end Nikodym.MultiQuad
