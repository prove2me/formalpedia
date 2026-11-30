-- Prove2me | Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
-- name    : CompositionAlgebras_Composition_Classification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:56:48.902197+00:00
-- url     : https://prove2.me/theorems/45555e25-e91e-4bf8-8e0f-2e17af4a6482
-- title:
--   Classification
-- statement:
--   Definitions and structural lemmas for Classification, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Classification.lean

import Definitions.hex_f1.hex_91.Def_CompositionAlgebras_Composition_Isomorphisms
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_d0.hex_f4.Thm_Complex_nf_eq
import Theorems.hex_be.hex_ac.Thm_CompositionAlgebra_CD_ip_eq
import Theorems.hex_9a.hex_88.Thm_CompositionAlgebra_CD_nf_eq
import Theorems.hex_51.hex_3a.Thm_CompositionAlgebra_IsCompSubalgebra_mul_mul_unit
import Theorems.hex_1c.hex_7c.Thm_CompositionAlgebra_IsCompSubalgebra_nf_add_mul_unit
import Theorems.hex_1f.hex_9d.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_mul
import Theorems.hex_f2.hex_21.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_unit
import Theorems.hex_be.hex_5c.Thm_CompositionAlgebra_cdQuaternionEquiv_coords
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
import Theorems.hex_0a.hex_fd.Thm_CompositionAlgebra_nf_add
import Theorems.hex_70.hex_0a.Thm_CompositionAlgebra_nf_eq_ip
import Theorems.hex_75.hex_4b.Thm_CompositionAlgebra_nf_eq_zero_iff
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_dd.hex_0e.Thm_CompositionAlgebra_nf_one
import Theorems.hex_f7.hex_9e.Thm_CompositionAlgebra_nf_smul
import Theorems.hex_15.hex_76.Thm_Octonion_add_coords
import Theorems.hex_3f.hex_3c.Thm_Octonion_conj_add
import Theorems.hex_de.hex_3e.Thm_Octonion_conj_smul
import Theorems.hex_dc.hex_b6.Thm_Octonion_conj_zero
import Theorems.hex_81.hex_6e.Thm_Octonion_neg_coords
import Theorems.hex_83.hex_8e.Thm_Octonion_nf_eq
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
import Theorems.hex_d7.hex_78.Thm_Quaternion_nf_eq
import Theorems.hex_90.hex_58.Thm_Real_nf_eq
attribute [local simp] CompositionAlgebra.CD.ip_eq
attribute [local simp] CompositionAlgebra.CD.nf_eq
attribute [local simp] CompositionAlgebra.cdQuaternionEquiv_coords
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
open scoped Quaternion
namespace CompositionAlgebra
universe u v w
structure CompEmb (D : Type v) (C : Type u)
    [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
    [CompositionAlgebra D]
    [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
    [CompositionAlgebra C] where
  /-- The underlying `ℝ`-linear map. -/
  toLinearMap : D →ₗ[ℝ] C
  /-- The unit is preserved. -/
  map_one : toLinearMap 1 = 1
  /-- The product is preserved. -/
  map_mul : ∀ x y : D, toLinearMap (x * y) = toLinearMap x * toLinearMap y
  /-- The norm form is preserved. -/
  map_nf : ∀ x : D, nf (toLinearMap x) = nf x
namespace CompEmb
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
omit [Nontrivial C] in
/-- An embedding preserves the form. This is the polarisation of `map_nf`, and it is what makes
the conjugation transport. -/
theorem map_ip (f : CompEmb D C) (x y : D) :
    ip (f.toLinearMap x) (f.toLinearMap y) = ip x y := by
  have h := f.map_nf (x + y)
  rw [map_add, nf_add, nf_add, f.map_nf, f.map_nf] at h
  linarith
omit [Nontrivial C] in
/-- An embedding is injective: it preserves the norm form, which is positive definite. -/
theorem injective (f : CompEmb D C) : Function.Injective f.toLinearMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := f.map_nf x
  rw [hx] at h
  refine nf_eq_zero_iff.mp ?_
  rw [← h, nf_eq_ip]
  simp
omit [Nontrivial C] in
/-- An embedding preserves the conjugation. Both sides are `(2⟪x,1⟫) • 1 - f x`. -/
theorem map_cstar (f : CompEmb D C) (x : D) :
    f.toLinearMap (cstar x) = cstar (f.toLinearMap x) := by
  have h1 : ip (f.toLinearMap x) (1 : C) = ip x 1 := by
    rw [← f.map_one, f.map_ip]
  rw [cstar_apply, cstar_apply, map_sub, map_smul, f.map_one, h1]
omit [Nontrivial C] in
/-- The range of an embedding is a composition subalgebra. -/
theorem range_isCompSubalgebra (f : CompEmb D C) :
    IsCompSubalgebra (LinearMap.range f.toLinearMap) where
  one_mem := ⟨1, f.map_one⟩
  mul_mem := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x * y, f.map_mul x y⟩
  cstar_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨cstar x, f.map_cstar x⟩
variable {E : Type w} [NonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
  [CompositionAlgebra E]
def congr (e : E ≃ₗ[ℝ] D) (he : IsCompIso e) (f : CompEmb D C) : CompEmb E C where
  toLinearMap := f.toLinearMap ∘ₗ (e : E →ₗ[ℝ] D)
  map_one := by
    show f.toLinearMap (e 1) = 1
    rw [he.map_one, f.map_one]
  map_mul x y := by
    show f.toLinearMap (e (x * y)) = f.toLinearMap (e x) * f.toLinearMap (e y)
    rw [he.map_mul, f.map_mul]
  map_nf x := by
    show nf (f.toLinearMap (e x)) = nf x
    rw [f.map_nf, he.map_nf]
omit [Nontrivial C] in
@[simp] theorem congr_apply (e : E ≃ₗ[ℝ] D) (he : IsCompIso e) (f : CompEmb D C) (x : E) :
    (f.congr e he).toLinearMap x = f.toLinearMap (e x) := rfl
noncomputable def toEquiv (f : CompEmb D C) (h : LinearMap.range f.toLinearMap = ⊤) :
    D ≃ₗ[ℝ] C :=
  LinearEquiv.ofBijective f.toLinearMap ⟨f.injective, LinearMap.range_eq_top.mp h⟩
omit [Nontrivial C] in
@[simp] theorem toEquiv_apply (f : CompEmb D C) (h : LinearMap.range f.toLinearMap = ⊤) (x : D) :
    f.toEquiv h x = f.toLinearMap x := rfl
end CompEmb
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type v} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
end CompositionAlgebra
namespace CompositionAlgebra
namespace CompEmb
universe u v
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
variable {D : Type v} [Ring D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D] [Nontrivial D]
theorem _root_.CompositionAlgebra.IsCompSubalgebra.mul_add_mul_unit
    {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
    (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
    {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) {c : C} (hc : c ∈ A) {d : C} (hd : d ∈ A) :
    (a + b * u) * (c + d * u) = (a * c - cstar d * b) + (d * a + b * cstar c) * u := by
  rw [mul_add, add_mul, add_mul, hA.mul_mul_unit hu ha hd, hA.unit_mul_mul hu b hc,
    hA.unit_mul_unit hu hnu hb hd, add_mul]
  abel
variable (f : CompEmb D C) {u : C}
  (hu : ∀ a ∈ LinearMap.range f.toLinearMap, ip u a = 0) (hnu : nf u = 1)
def doubleMap : CD D →ₗ[ℝ] C where
  toFun x := f.toLinearMap x.fst + (f.toLinearMap x.snd) * u
  map_add' x y := by
    show f.toLinearMap (x.fst + y.fst) + (f.toLinearMap (x.snd + y.snd)) * u = _
    rw [map_add, map_add, add_mul]
    abel
  map_smul' r x := by
    show f.toLinearMap (r • x.fst) + (f.toLinearMap (r • x.snd)) * u = _
    rw [map_smul, map_smul, smul_mul_assoc]
    simp [smul_add]
omit [Nontrivial C] in
@[simp] theorem doubleMap_apply (x : CD D) :
    f.doubleMap (u := u) x = f.toLinearMap x.fst + (f.toLinearMap x.snd) * u := rfl
include hu hnu
def double : CompEmb (CD D) C where
  toLinearMap := f.doubleMap (u := u)
  map_one := by
    show f.toLinearMap (1 : CD D).fst + (f.toLinearMap (1 : CD D).snd) * u = 1
    rw [CD.fst_one, CD.snd_one, f.map_one, map_zero, zero_mul, add_zero]
  map_mul x y := by
    have hA := f.range_isCompSubalgebra
    show f.toLinearMap (x * y).fst + (f.toLinearMap (x * y).snd) * u
        = (f.toLinearMap x.fst + (f.toLinearMap x.snd) * u) *
          (f.toLinearMap y.fst + (f.toLinearMap y.snd) * u)
    rw [hA.mul_add_mul_unit hu hnu ⟨x.fst, rfl⟩ ⟨x.snd, rfl⟩ ⟨y.fst, rfl⟩ ⟨y.snd, rfl⟩,
      CD.fst_mul, CD.snd_mul, map_sub, map_add, f.map_mul, f.map_mul, f.map_mul, f.map_mul,
      f.map_cstar, f.map_cstar]
  map_nf x := by
    have hA := f.range_isCompSubalgebra
    show nf (f.toLinearMap x.fst + (f.toLinearMap x.snd) * u) = _
    rw [hA.nf_add_mul_unit hu hnu ⟨x.fst, rfl⟩ ⟨x.snd, rfl⟩, f.map_nf, f.map_nf, CD.nf_eq]
@[simp] theorem double_apply (x : CD D) :
    (f.double hu hnu).toLinearMap x = f.toLinearMap x.fst + (f.toLinearMap x.snd) * u := rfl
end CompEmb
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C] [Nontrivial C]
def realCompEmb : CompEmb ℝ C where
  toLinearMap := LinearMap.toSpanSingleton ℝ C 1
  map_one := by simp [LinearMap.toSpanSingleton]
  map_mul x y := by
    show (x * y) • (1 : C) = (x • (1 : C)) * (y • (1 : C))
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
  map_nf x := by
    show nf (x • (1 : C)) = nf x
    rw [nf_smul, nf_one, Real.nf_eq]
    ring
variable [FiniteDimensional ℝ C]
end CompositionAlgebra


