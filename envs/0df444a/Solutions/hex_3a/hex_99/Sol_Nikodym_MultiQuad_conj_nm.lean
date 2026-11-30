-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_nm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:46:12.002613+00:00
-- url     : https://prove2.me/submissions/6c098f14-9722-4d55-9d4d-87a82527a11d

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_98.hex_d1.Thm_Nikodym_MultiQuad_conj_comp_conj
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_21.hex_cd.Thm_Nikodym_MultiQuad_reduce_gen
import Theorems.hex_7e.hex_9f.Thm_Nikodym_MultiQuad_reduce_intCast
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one
attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.reduce_gen
attribute [local simp] Nikodym.MultiQuad.reduce_intCast
attribute [local simp] Nikodym.MultiQuad.sgn_empty



set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (δ : Fin m → ℤˣ) (x : Order r) :
    conj r δ (nm r x) = nm r x := by
  simp only [nm, map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft δ) _ _ fun ε ↦ ?_
  rw [Equiv.coe_mulLeft]
  exact RingHom.congr_fun (conj_comp_conj r δ ε) x
end Nikodym.MultiQuad
