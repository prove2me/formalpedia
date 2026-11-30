-- Prove2me | solution 1 for Nikodym.MultiQuad.reduce_gen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:32:26.603469+00:00
-- url     : https://prove2.me/submissions/aca1310b-3f36-4258-afc3-b56b09856cfa

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one



set_option autoImplicit true
open MvPolynomial
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) {F : Type*} [Field F] (s : Fin m → F)
    (hs : ∀ j, s j ^ 2 = (r j : F)) (j : Fin m) :
    reduce r s hs (gen r j) = s j := by
  simp [reduce, gen]
end Nikodym.MultiQuad
