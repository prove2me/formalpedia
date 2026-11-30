-- Prove2me | Definitions.hex_16.hex_14.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerDefs
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_EulerDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:04.216443+00:00
-- url     : https://prove2.me/theorems/16149a8d-6ebd-52d9-9890-de8614e7bbb5
-- title:
--   Euler Defs
-- statement:
--   Definitions and structural lemmas for Euler Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/EulerDefs.lean

import Mathlib
import Definitions.hex_1e.hex_90.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsG
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_a9.hex_b3.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_FinCoh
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
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_38.hex_68.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_subG_normal_iff
import Theorems.hex_c1.hex_b3.Thm_ReciprocityTheory_Neutral_Cmp_norm_map_GK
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
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe


set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField.Euler
open _root_.Neutral.B1
noncomputable section
section Q
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul R M]
def qEd (p d : ℕ) (rho : Representation R G M) : ℚ :=
  ((Nat.card (H0 rho) : ℚ) * (Nat.card (H2 rho) : ℚ) * (p : ℚ) ^ (d * padicValNat p (Nat.card M))) /
    (Nat.card (H1 rho) : ℚ)
def SimpleRep (rho : Representation R G M) : Prop :=
  Nontrivial M ∧ ∀ S : Submodule R M, (∀ g, ∀ m ∈ S, rho g m ∈ S) → S = ⊥ ∨ S = ⊤
def fnRep (rho : Representation R G M) (U : Subgroup G) : Representation R G (G ⧸ U → M) where
  toFun g :=
    { toFun := fun F x => rho g (F (g⁻¹ • x))
      map_add' := fun F F' => funext fun x => map_add (rho g) _ _
      map_smul' := fun c F => funext fun x => map_smul (rho g) _ _ }
  map_one' := LinearMap.ext fun F => funext fun x => by
    show rho 1 (F ((1 : G)⁻¹ • x)) = F x
    rw [inv_one, one_smul, map_one]; rfl
  map_mul' g h := LinearMap.ext fun F => funext fun x => by
    show rho (g * h) (F ((g * h)⁻¹ • x)) = rho g (rho h (F (h⁻¹ • g⁻¹ • x)))
    rw [mul_inv_rev, mul_smul, map_mul]; rfl
def intRep (rho : Representation R G M) : Representation ℤ G M where
  toFun g := (rho g).toAddMonoidHom.toIntLinearMap
  map_one' := LinearMap.ext fun m => by
    show rho 1 m = m
    rw [map_one]; rfl
  map_mul' g h := LinearMap.ext fun m => by
    show rho (g * h) m = rho g (rho h m)
    rw [map_mul]; rfl
end Q
def qE (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {R : Type} [CommRing R]
    {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousConstSMul R M] (rho : Representation R (GK p K) M) : ℚ :=
  qEd p (Module.finrank ℚ_[p] K) rho
section ZG
variable (G : Type) [Group G]
abbrev ZG : Type := MonoidAlgebra ℤ G
variable {G} (l : ℕ) (D A : Type) [AddCommGroup D] [Module (ZG G) D] [AddCommGroup A] [Module (ZG G) A]
def mulL : A →ₗ[ZG G] A := l • LinearMap.id
abbrev modL : Type := A ⧸ LinearMap.range (mulL (G := G) l A)
abbrev torL : Submodule (ZG G) A := LinearMap.ker (mulL (G := G) l A)
def eps : ℚ := (Nat.card (D →ₗ[ZG G] modL (G := G) l A) : ℚ) / (Nat.card (D →ₗ[ZG G] torL (G := G) l A) : ℚ)
variable (G) in

def fixG : Type := {d : D // ∀ g : G, MonoidAlgebra.of ℤ G g • d = d}
end ZG
section Hom
variable (N : Type) [Group N] [TopologicalSpace N] (M : Type) [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M]
def homSub : AddSubgroup (N → M) where
  carrier := {f | Continuous f ∧ ∀ a b, f (a * b) = f a + f b}
  zero_mem' := ⟨continuous_const, fun _ _ => (add_zero (0 : M)).symm⟩
  add_mem' := fun {f f'} hf hf' => ⟨hf.1.add hf'.1, fun a b => by
    show f (a * b) + f' (a * b) = f a + f' a + (f b + f' b)
    rw [hf.2, hf'.2]; abel⟩
  neg_mem' := fun {f} hf => ⟨hf.1.neg, fun a b => by
    show - f (a * b) = - f a + - f b
    rw [hf.2]; abel⟩
end Hom
def conjN {G : Type} [Group G] (N : Subgroup G) [hN : N.Normal] (s : G) (g : N) : N :=
  ⟨s⁻¹ * g * s, by simpa using hN.conj_mem g.1 g.2 s⁻¹⟩
section OL
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
def OLadd : AddSubgroup (PadicAlgCl p) where
  carrier := {x | x ∈ L ∧ ‖x‖ ≤ 1}
  zero_mem' := ⟨L.zero_mem, by simp⟩
  add_mem' := fun {x y} hx hy => ⟨L.add_mem hx.1 hy.1,
    (PadicAlgCl.isNonarchimedean p x y).trans (max_le hx.2 hy.2)⟩
  neg_mem' := fun {x} hx => ⟨L.neg_mem hx.1, by rw [norm_neg]; exact hx.2⟩
variable {p K L}
def integerRingGaloisAction (hKL : K ≤ L) [hN : (subG p K L).Normal] : Representation ℤ (GK p K) (OLadd p L) where
  toFun σ := AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨σ x.1, (subG_normal_iff hKL).1 hN σ x.1 x.2.1, by rw [norm_map_GK]; exact x.2.2⟩
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1) }
  map_one' := rfl
  map_mul' _ _ := rfl
def OLrep (hKL : K ≤ L) [(subG p K L).Normal] : Representation ℤ (GalLK p K L) (OLadd p L) :=
  QuotientGroup.lift (subG p K L) (integerRingGaloisAction hKL) fun _ hσ =>
    LinearMap.ext fun x => Subtype.ext (hσ x.1 x.2.1)
end OL
end
end ReciprocityTheory.DiscreteGroups.LocalClassField.Euler


