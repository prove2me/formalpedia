-- Prove2me | Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
-- name    : CompositionAlgebras_Composition_Isomorphisms
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T07:20:03.28713+00:00
-- url     : https://prove2.me/theorems/f191ac53-1745-5ba2-8b7d-8a6d140a8e03
-- title:
--   Isomorphisms
-- statement:
--   Definitions and structural lemmas for Isomorphisms, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Isomorphisms.lean

import Definitions.hex_71.hex_d9.Def_CompositionAlgebras_Composition_CayleyDickson
import Definitions.hex_a6.hex_2f.Def_CompositionAlgebras_Composition_Instances
import Theorems.hex_d7.hex_38.Thm_CompositionAlgebra_CD_cstar_eq
import Theorems.hex_be.hex_ac.Thm_CompositionAlgebra_CD_ip_eq
import Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
import Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_3f.hex_3c.Thm_Octonion_conj_add
import Theorems.hex_de.hex_3e.Thm_Octonion_conj_smul
import Theorems.hex_dc.hex_b6.Thm_Octonion_conj_zero
import Theorems.hex_6d.hex_62.Thm_Octonion_ext
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_7c.hex_15.Thm_Octonion_octIp_add_left
import Theorems.hex_a1.hex_e0.Thm_Octonion_octIp_add_right
import Theorems.hex_bd.hex_42.Thm_Octonion_octIp_smul_left
import Theorems.hex_03.hex_13.Thm_Octonion_octIp_smul_right
import Theorems.hex_b6.hex_80.Thm_Octonion_octIp_zero_left
import Theorems.hex_8e.hex_ce.Thm_Octonion_octIp_zero_right
import Theorems.hex_03.hex_38.Thm_Octonion_re_conj
import Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
import Theorems.hex_90.hex_c4.Thm_Octonion_zero_coords
import Theorems.hex_89.hex_29.Thm_P2M_Octonion_mul_zero__99c2eb58d618
import Theorems.hex_b1.hex_54.Thm_P2M_Octonion_zero_mul__d2b91823ac9e
attribute [local ext] Octonion.ext
attribute [local simp] CompositionAlgebra.CD.ip_eq
attribute [local simp] CompositionAlgebra.CD.nf_eq
attribute [local simp] CompositionAlgebra.cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.nf_neg
attribute [local simp] Octonion.add_coords
attribute [local simp] Octonion.conj_add
attribute [local simp] Octonion.conj_smul
attribute [local simp] Octonion.conj_zero
attribute [local simp] Octonion.neg_coords
attribute [local simp] Octonion.octIp_add_left
attribute [local simp] Octonion.octIp_add_right
attribute [local simp] Octonion.octIp_smul_left
attribute [local simp] Octonion.octIp_smul_right
attribute [local simp] Octonion.octIp_zero_left
attribute [local simp] Octonion.octIp_zero_right
attribute [local simp] Octonion.re_conj
attribute [local simp] Octonion.smul_coords
attribute [local simp] Octonion.zero_coords
attribute [local simp] P2M_Octonion_mul_zero__99c2eb58d618
attribute [local simp] P2M_Octonion_zero_mul__d2b91823ac9e


set_option autoImplicit true
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
open CompositionAlgebra
open scoped Quaternion
namespace CompositionAlgebra
universe u v
structure IsCompIso {C : Type u} {D : Type v}
    [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
    [CompositionAlgebra C]
    [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
    [CompositionAlgebra D]
    (f : C ≃ₗ[ℝ] D) : Prop where
  /-- The unit is preserved. -/
  map_one : f 1 = 1
  /-- The product is preserved. -/
  map_mul : ∀ x y : C, f (x * y) = f x * f y
  /-- The norm form is preserved. -/
  map_nf : ∀ x : C, nf (f x) = nf x
end CompositionAlgebra
@[simp] theorem Real.cstar_eq (r : ℝ) : cstar r = r := by
  have h : ip r (1 : ℝ) = r := by show r * 1 = r; ring
  rw [cstar_apply, h]; simp; ring
@[simp] theorem Complex.cstar_eq (z : ℂ) : cstar z = ⟨z.re, -z.im⟩ := by
  have h : ip z (1 : ℂ) = z.re := by show z.re * 1 + z.im * 0 = z.re; ring
  rw [cstar_apply, h]
  apply Complex.ext <;> simp <;> ring
theorem Quaternion.cstar_eq (q : ℍ[ℝ]) :
    cstar q = ⟨q.re, -q.imI, -q.imJ, -q.imK⟩ := by
  have h : ip q (1 : ℍ[ℝ]) = q.re := by
    show q.re * 1 + q.imI * 0 + q.imJ * 0 + q.imK * 0 = q.re; ring
  rw [cstar_apply, h]
  ext <;> simp <;> ring
@[simp] theorem Quaternion.cstar_re (q : ℍ[ℝ]) : (cstar q).re = q.re := by
  rw [Quaternion.cstar_eq]
@[simp] theorem Quaternion.cstar_imI (q : ℍ[ℝ]) : (cstar q).imI = -q.imI := by
  rw [Quaternion.cstar_eq]
@[simp] theorem Quaternion.cstar_imJ (q : ℍ[ℝ]) : (cstar q).imJ = -q.imJ := by
  rw [Quaternion.cstar_eq]
@[simp] theorem Quaternion.cstar_imK (q : ℍ[ℝ]) : (cstar q).imK = -q.imK := by
  rw [Quaternion.cstar_eq]
namespace CompositionAlgebra
def cdRealEquiv : CD ℝ ≃ₗ[ℝ] ℂ where
  toFun x := ⟨x.fst, x.snd⟩
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  invFun z := CD.mk z.re z.im
  left_inv x := by apply CD.ext <;> rfl
  right_inv z := by apply Complex.ext <;> rfl
@[simp] theorem cdRealEquiv_re (x : CD ℝ) : (cdRealEquiv x).re = x.fst := rfl
@[simp] theorem cdRealEquiv_im (x : CD ℝ) : (cdRealEquiv x).im = x.snd := rfl
def cdComplexEquiv : CD ℂ ≃ₗ[ℝ] ℍ[ℝ] where
  toFun x := ⟨x.fst.re, x.fst.im, x.snd.re, x.snd.im⟩
  map_add' x y := by ext <;> rfl
  map_smul' r x := by
    -- ★ `show` realigns the `SMul` on `ℍ[ℝ]`: the one carried by `Module ℝ ℍ[ℝ]` is a
    -- different *term* from `Quaternion.instSMul`, so the componentwise simp lemmas do not
    -- match the goal as stated. They are definitionally equal, which is all `show` needs.
    show (⟨(r • x).fst.re, (r • x).fst.im, (r • x).snd.re, (r • x).snd.im⟩ : ℍ[ℝ])
        = r • (⟨x.fst.re, x.fst.im, x.snd.re, x.snd.im⟩ : ℍ[ℝ])
    ext <;> simp
  invFun q := CD.mk ⟨q.re, q.imI⟩ ⟨q.imJ, q.imK⟩
  left_inv x := by apply CD.ext <;> apply Complex.ext <;> rfl
  right_inv q := by ext <;> rfl
@[simp] theorem cdComplexEquiv_re (x : CD ℂ) : (cdComplexEquiv x).re = x.fst.re := rfl
@[simp] theorem cdComplexEquiv_imI (x : CD ℂ) : (cdComplexEquiv x).imI = x.fst.im := rfl
@[simp] theorem cdComplexEquiv_imJ (x : CD ℂ) : (cdComplexEquiv x).imJ = x.snd.re := rfl
@[simp] theorem cdComplexEquiv_imK (x : CD ℂ) : (cdComplexEquiv x).imK = x.snd.im := rfl
def cdQuaternionEquiv : CD ℍ[ℝ] ≃ₗ[ℝ] Octonion where
  toFun x := ⟨![x.fst.re, x.fst.imI, x.fst.imJ, x.snd.re,
                x.fst.imK, x.snd.imJ, -x.snd.imK, x.snd.imI]⟩
  map_add' x y := by ext i; fin_cases i <;> first | rfl | exact neg_add _ _
  map_smul' r x := by
    show (⟨![(r • x).fst.re, (r • x).fst.imI, (r • x).fst.imJ, (r • x).snd.re,
             (r • x).fst.imK, (r • x).snd.imJ, -(r • x).snd.imK, (r • x).snd.imI]⟩ : Octonion)
        = r • (⟨![x.fst.re, x.fst.imI, x.fst.imJ, x.snd.re,
             x.fst.imK, x.snd.imJ, -x.snd.imK, x.snd.imI]⟩ : Octonion)
    ext i; fin_cases i <;> simp
  invFun o := CD.mk ⟨o.coords 0, o.coords 1, o.coords 2, o.coords 4⟩
                    ⟨o.coords 3, o.coords 7, o.coords 5, -o.coords 6⟩
  left_inv x := by apply CD.ext <;> ext <;> first | rfl | exact neg_neg _
  right_inv o := by ext i; fin_cases i <;> first | rfl | exact neg_neg _
end CompositionAlgebra


