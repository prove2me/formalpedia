-- Prove2me | Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosureBaseChangeMapsAndRetraction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosureBaseChangeMapsAndRetraction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:15:51.65913+00:00
-- url     : https://prove2.me/theorems/6c5313e6-b14d-51dc-af2c-8c6808d771c3
-- title:
--   Exists Closure Base Change Maps And Retraction
-- statement:
--   Definitions and structural lemmas for Exists Closure Base Change Maps And Retraction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosureBaseChangeMapsAndRetraction.lean

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Theorems.hex_77.hex_cd.Thm_GlobalTheory_KeyOriginBC_inclD_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
noncomputable section
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
def tlift {B P Q Z : Type} [CommRing B] [CommRing P] [CommRing Q] [CommRing Z] [Algebra B P]
    [Algebra B Q] (u : P →+* Z) (v : Q →+* Z) (h : u.comp (algebraMap B P) = v.comp (algebraMap B Q)) :
    P ⊗[B] Q →+* Z :=
  letI : Algebra B Z := (v.comp (algebraMap B Q)).toAlgebra
  (Algebra.TensorProduct.productMap
    (⟨u, fun r => congrArg (fun w : B →+* Z => w r) h⟩ : P →ₐ[B] Z)
    (⟨v, fun _ => rfl⟩ : Q →ₐ[B] Z)).toRingHom
theorem tlift_tmul {B P Q Z : Type} [CommRing B] [CommRing P] [CommRing Q] [CommRing Z] [Algebra B P]
    [Algebra B Q] (u : P →+* Z) (v : Q →+* Z) (h : u.comp (algebraMap B P) = v.comp (algebraMap B Q))
    (p : P) (q : Q) : tlift u v h (p ⊗ₜ[B] q) = u p * v q := by
  simp [tlift, Algebra.TensorProduct.productMap_apply_tmul]
theorem exists_mul_mem_closure (A R DA : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing DA]
    [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA] (d : DA) :
    ∃ a ∈ nonZeroDivisors A, baseHom A R DA (algebraMap A R a) * d ∈ closure A R DA := by
  letI := (baseHom A R DA).toAlgebra
  haveI : IsScalarTower R (GenFib A R) DA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, hm⟩, hmi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Algebra.algebraMapSubmonoid R (nonZeroDivisors A)) (Rₘ := GenFib A R) d
    (Algebra.IsIntegral.isIntegral d)
  obtain ⟨a, ha, rfl⟩ := hm
  refine ⟨a, ha, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hmi
  exact hmi
def denC (A R DA : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing DA]
    [Algebra (GenFib A R) DA] : Submonoid (closure A R DA) :=
  (nonZeroDivisors A).map ((algebraMap R (closure A R DA)).comp (algebraMap A R))
theorem isLocalization_closure (A R DA : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing DA]
    [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA] :
    IsLocalization (denC A R DA) DA := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    show IsUnit (algebraMap (GenFib A R) DA (algebraMap R (GenFib A R) (algebraMap A R a)))
    exact (IsLocalization.map_units (GenFib A R)
      (⟨algebraMap A R a, a, ha, rfl⟩ : Algebra.algebraMapSubmonoid R (nonZeroDivisors A))).map _
  · intro d
    obtain ⟨a, ha, hd⟩ := exists_mul_mem_closure A R DA d
    refine ⟨(⟨_, hd⟩, ⟨_, a, ha, rfl⟩), ?_⟩
    show d * baseHom A R DA (algebraMap A R a) = baseHom A R DA (algebraMap A R a) * d
    ring
  · intro x y h
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; exact Subtype.ext h⟩
end GlobalTheory.KeyOriginBCMaps
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
section Maps
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁]
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
def den (A₁ R₁ S : Type) [CommRing A₁] [CommRing R₁] [Algebra A₁ R₁] [CommRing S] [Algebra R₁ S] :
    Submonoid S :=
  (nonZeroDivisors A₁).map ((algebraMap R₁ S).comp (algebraMap A₁ R₁))
variable (A R A₁ R₁ DA S) in

abbrev EM : Type :=
  Localization (Algebra.algebraMapSubmonoid (S ⊗[R] closure A R DA) (den A₁ R₁ S))
theorem isUnit_EM {m : S} (hm : m ∈ den A₁ R₁ S) : IsUnit (algebraMap S (EM A R A₁ R₁ DA S) m) := by
  rw [IsScalarTower.algebraMap_apply S (S ⊗[R] closure A R DA)]
  exact IsLocalization.map_units (EM A R A₁ R₁ DA S)
    (⟨algebraMap S (S ⊗[R] closure A R DA) m, m, hm, rfl⟩ :
      Algebra.algebraMapSubmonoid (S ⊗[R] closure A R DA) (den A₁ R₁ S))
theorem incl_base (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) (r : R) :
    (Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S ⊗[R₁] BC β DA)
        (inclD β DA (baseHom A R DA r)) = algebraMap S (S ⊗[R₁] BC β DA) (algebraMap R S r) := by
  have h1 : inclD β DA (baseHom A R DA r) = algebraMap R₁ (BC β DA) (κ r) := by
    rw [hD]
    show ((inclD β DA).comp (algebraMap (GenFib A R) DA)) (algebraMap R (GenFib A R) r) = _
    rw [inclD_algebraMap, RingHom.comp_apply, ← RingHom.comp_apply β, hβ]
    rfl
  rw [h1, AlgHom.commutes, hRS, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
theorem inclC_base (hRS : algebraMap R S = (algebraMap R₁ S).comp κ) (r : R) :
    algebraMap (S ⊗[R] closure A R DA) (EM A R A₁ R₁ DA S)
        ((Algebra.TensorProduct.includeRight : closure A R DA →ₐ[R] S ⊗[R] closure A R DA)
          (algebraMap R (closure A R DA) r)) =
      algebraMap S (EM A R A₁ R₁ DA S) (algebraMap R₁ S (κ r)) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S (S ⊗[R] closure A R DA),
    ← IsScalarTower.algebraMap_apply, hRS, RingHom.comp_apply]
end Maps
end GlobalTheory.KeyOriginBCMaps
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
section Maps2
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁]
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
theorem phi_compat (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) :
    (algebraMap S (S ⊗[R₁] BC β DA)).comp (algebraMap R S) =
      (((Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S ⊗[R₁] BC β DA).toRingHom.comp
      (inclD β DA)).comp (closure A R DA).subtype).comp (algebraMap R (closure A R DA)) := by
  apply RingHom.ext; intro r
  simp only [RingHom.comp_apply]
  exact (incl_base hRS hβ hD r).symm
def phi (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) :
    S ⊗[R] closure A R DA →ₐ[S] S ⊗[R₁] BC β DA where
  toRingHom := tlift (algebraMap S (S ⊗[R₁] BC β DA))
    (((Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S ⊗[R₁] BC β DA).toRingHom.comp
      (inclD β DA)).comp (closure A R DA).subtype) (phi_compat hRS hβ hD)
  commutes' s := by
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, tlift_tmul]
    simp
variable (A R DA S) in

def uOne : GenFib A₁ R₁ →+* EM A R A₁ R₁ DA S :=
  IsLocalization.lift (M := Algebra.algebraMapSubmonoid R₁ (nonZeroDivisors A₁))
    (g := (algebraMap S (EM A R A₁ R₁ DA S)).comp (algebraMap R₁ S)) (by
      rintro ⟨_, a, ha, rfl⟩
      exact isUnit_EM ⟨a, ha, rfl⟩)
end Maps2
end GlobalTheory.KeyOriginBCMaps
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
section Maps3
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
theorem fa_mem (hf : Function.Injective f) {a : A} (ha : a ∈ nonZeroDivisors A) :
    f a ∈ nonZeroDivisors A₁ :=
  mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.ne_zero ha (hf (by rw [h, map_zero])))
variable (S) in

def vOne (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ) : DA →+* EM A R A₁ R₁ DA S :=
  haveI := isLocalization_closure A R DA
  IsLocalization.lift (M := denC A R DA)
    (g := (algebraMap (S ⊗[R] closure A R DA) (EM A R A₁ R₁ DA S)).comp
      (Algebra.TensorProduct.includeRight : closure A R DA →ₐ[R] S ⊗[R] closure A R DA).toRingHom) (by
    rintro ⟨_, a, ha, rfl⟩
    show IsUnit (algebraMap (S ⊗[R] closure A R DA) (EM A R A₁ R₁ DA S)
      ((Algebra.TensorProduct.includeRight : closure A R DA →ₐ[R] S ⊗[R] closure A R DA)
        (algebraMap R _ (algebraMap A R a))))
    rw [inclC_base hRS, ← RingHom.comp_apply κ, hκ, RingHom.comp_apply]
    exact isUnit_EM ⟨f a, fa_mem hf ha, rfl⟩)
theorem vOne_coe (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ) (c : closure A R DA) :
    vOne S hf hκ hRS (c : DA) =
      algebraMap (S ⊗[R] closure A R DA) (EM A R A₁ R₁ DA S) ((1 : S) ⊗ₜ[R] c) := by
  haveI := isLocalization_closure A R DA
  exact IsLocalization.lift_eq (M := denC A R DA) (S := DA) _ c
theorem vD_compat (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ) :
    ((uOne A R DA S : GenFib A₁ R₁ →+* EM A R A₁ R₁ DA S) : Over β →+* EM A R A₁ R₁ DA S).comp
        (algebraMap (GenFib A R) (Over β)) =
      (vOne S hf hκ hRS).comp (algebraMap (GenFib A R) DA) := by
  apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid R (nonZeroDivisors A))
  apply RingHom.ext; intro r
  show uOne A R DA S (β (algebraMap R (GenFib A R) r)) =
    vOne S hf hκ hRS (((algebraMap R (closure A R DA) r : closure A R DA) : DA))
  rw [← RingHom.comp_apply β, hβ, RingHom.comp_apply, vOne_coe]
  have h3 := inclC_base (A := A) (A₁ := A₁) (DA := DA) hRS r
  simp only [Algebra.TensorProduct.includeRight_apply] at h3
  rw [h3]
  exact IsLocalization.lift_eq _ _
end Maps3
end GlobalTheory.KeyOriginBCMaps
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
section Maps4
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
variable (S) in

def vD (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ) :
    BC β DA →+* EM A R A₁ R₁ DA S :=
  tlift ((uOne A R DA S : GenFib A₁ R₁ →+* EM A R A₁ R₁ DA S) : Over β →+* EM A R A₁ R₁ DA S)
    (vOne S hf hκ hRS) (vD_compat hf hκ hRS hβ)
theorem vD_tmul (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (g : Over β) (d : DA) :
    vD S hf hκ hRS hβ (g ⊗ₜ[GenFib A R] d) =
      (uOne A R DA S : GenFib A₁ R₁ →+* EM A R A₁ R₁ DA S) g * vOne S hf hκ hRS d :=
  tlift_tmul _ _ _ g d
theorem psi_compat (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) :
    (algebraMap S (EM A R A₁ R₁ DA S)).comp (algebraMap R₁ S) =
      (vD S hf hκ hRS hβ).comp (algebraMap R₁ (BC β DA)) := by
  apply RingHom.ext; intro r
  rw [RingHom.comp_apply, RingHom.comp_apply, hD]
  show _ = vD S hf hκ hRS hβ ((show Over β from algebraMap R₁ (GenFib A₁ R₁) r) ⊗ₜ[GenFib A R] (1 : DA))
  rw [vD_tmul, map_one, mul_one]
  show _ = uOne A R DA S (algebraMap R₁ (GenFib A₁ R₁) r)
  unfold uOne
  rw [IsLocalization.lift_eq]
  rfl
variable (S) in

def psi (hf : Function.Injective f) (hκ : κ.comp (algebraMap A R) = (algebraMap A₁ R₁).comp f)
    (hRS : algebraMap R S = (algebraMap R₁ S).comp κ)
    (hβ : β.comp (algebraMap R (GenFib A R)) = (algebraMap R₁ (GenFib A₁ R₁)).comp κ)
    (hD : algebraMap R₁ (BC β DA) = baseHom A₁ R₁ (BC β DA)) :
    S ⊗[R₁] BC β DA →ₐ[S] EM A R A₁ R₁ DA S where
  toRingHom := tlift (algebraMap S (EM A R A₁ R₁ DA S)) (vD S hf hκ hRS hβ) (psi_compat hf hκ hRS hβ hD)
  commutes' s := by
    simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
      MonoidHom.coe_coe]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, tlift_tmul]
    simp
end Maps4
end GlobalTheory.KeyOriginBCMaps
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
section Maps5
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
end Maps5
end GlobalTheory.KeyOriginBCMaps
namespace GlobalTheory.KeyOriginBCMaps
attribute [local instance] closureAlg
section Maps6
variable {A R A₁ R₁ : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
  [CommRing A₁] [IsDomain A₁] [CommRing R₁] [Algebra A₁ R₁] {f : A →+* A₁}
  {κ : R →+* R₁} {β : GenFib A R →+* GenFib A₁ R₁}
  {DA : Type} [CommRing DA] [Algebra (GenFib A R) DA] [Algebra.IsIntegral (GenFib A R) DA]
  {S : Type} [CommRing S] [Algebra R₁ S] [Algebra R S] [Algebra R₁ (BC β DA)]
end Maps6
end GlobalTheory.KeyOriginBCMaps


