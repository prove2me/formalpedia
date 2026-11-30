-- Prove2me | Definitions.hex_65.hex_ba.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KummerA
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_KummerA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T17:37:30.245731+00:00
-- url     : https://prove2.me/theorems/65bad22d-1dc4-4791-837c-91edc3a22cb8
-- title:
--   Kummer A
-- statement:
--   Definitions and structural lemmas for Kummer A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/KummerA.lean

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_54.hex_52.Def_ReciprocityTheory_GroupCohomology_LowLES
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero


set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer
open _root_.Neutral.B1
noncomputable section
def quotAddCongr {R R' A A' : Type} [Ring R] [Ring R'] [AddCommGroup A] [AddCommGroup A'] [Module R A] [Module R' A']
    (P : Submodule R A) (P' : Submodule R' A') (e : A ≃+ A') (h : ∀ x, x ∈ P ↔ e x ∈ P') : (A ⧸ P) ≃+ (A' ⧸ P') :=
  QuotientAddGroup.congr P.toAddSubgroup P'.toAddSubgroup e (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).1 hx
    · intro hy
      exact ⟨e.symm y, (h _).2 (by simpa using hy), by simp⟩)
section Scalars
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  (rho : Representation R G M) (rho' : Representation ℤ G M) (h : ∀ g m, rho g m = rho' g m)
def oneCocyclesScalarEquiv : Z1 rho ≃+ Z1 rho' where
  toFun f := ⟨f.1, f.2.1, fun g k => by rw [← h]; exact f.2.2 g k⟩
  invFun f := ⟨f.1, f.2.1, fun g k => by rw [h]; exact f.2.2 g k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
def twoCocyclesScalarEquiv : Z2 rho ≃+ Z2 rho' where
  toFun f := ⟨f.1, f.2.1, fun g k l => by rw [← h]; exact f.2.2 g k l⟩
  invFun f := ⟨f.1, f.2.1, fun g k l => by rw [h]; exact f.2.2 g k l⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
def h1ScalarEquiv : H1 rho ≃+ H1 rho' :=
  quotAddCongr _ _ (oneCocyclesScalarEquiv rho rho' h) fun f => by
    show f.1 ∈ Bd1 rho ↔ f.1 ∈ Bd1 rho'
    simp only [mem_contCoboundaries1, h]
def h2ScalarEquiv : H2 rho ≃+ H2 rho' :=
  quotAddCongr _ _ (twoCocyclesScalarEquiv rho rho' h) fun f => by
    show f.1 ∈ Bd2 rho ↔ f.1 ∈ Bd2 rho'
    have hd : ∀ c : G → M, d1 rho c = d1 rho' c := fun c => by
      funext x
      show rho x.1 (c x.2) - c (x.1 * x.2) + c x.1 = rho' x.1 (c x.2) - c (x.1 * x.2) + c x.1
      rw [h]
    simp only [mem_contCoboundaries2, hd]
end Scalars
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) [NeZero n]
theorem contAction_kbarRep : ReciprocityTheory.Gal.ContAction (kbarRep p K) := by
  show Continuous fun q : GK p K × KbarMult p => kbarRep p K q.1 q.2
  rw [continuous_prod_of_discrete_right]
  intro x
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun σ₀ => ?_)
  have hx := stabilizer_isOpen_of_isIntegral (K := K) (L := PadicAlgCl p)
    ((Additive.toMul x : (PadicAlgCl p)ˣ) : PadicAlgCl p)
  refine ⟨_, hx.preimage (continuous_const_mul σ₀⁻¹), ?_, ?_⟩
  · simp
  · intro σ hσ
    have h1 : (σ₀⁻¹ * σ) ((Additive.toMul x : (PadicAlgCl p)ˣ) : PadicAlgCl p) = (Additive.toMul x : (PadicAlgCl p)ˣ) := hσ
    have h2 : σ ((Additive.toMul x : (PadicAlgCl p)ˣ) : PadicAlgCl p) = σ₀ (Additive.toMul x : (PadicAlgCl p)ˣ) := by
      have := congrArg σ₀ h1
      simpa [AlgEquiv.mul_apply] using this
    exact Units.ext h2
def kT : ReciprocityTheory.Coh.TRep ℤ (GK p K) where
  V := KbarMult p
  rho := kbarRep p K
  cont := contAction_kbarRep p K
def muRep : Representation ℤ (GK p K) (ZMod n) where
  toFun g := (charRep (cycK p K n) g).toAddMonoidHom.toIntLinearMap
  map_one' := LinearMap.ext fun x => by
    show charRep (cycK p K n) 1 x = x
    rw [map_one]; rfl
  map_mul' g h := LinearMap.ext fun x => by
    show charRep (cycK p K n) (g * h) x = charRep (cycK p K n) g (charRep (cycK p K n) h x)
    rw [map_mul]; rfl
variable {p n}
def muMap (ζ : (PadicAlgCl p)ˣ) (hζ : ζ ^ n = 1) : ZMod n →ₗ[ℤ] KbarMult p :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun k => (Additive.ofMul (ζ ^ k.val) : KbarMult p)
      map_zero' := by simp; rfl
      map_add' := fun a b => by
        show ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val
        rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add] }
variable (p n) in

def powMap : KbarMult p →ₗ[ℤ] KbarMult p := (n : ℤ) • LinearMap.id
end
end ReciprocityTheory.DiscreteGroups.LocalClassField.Kummer


