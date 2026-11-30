-- Prove2me | Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:05:29.879294+00:00
-- url     : https://prove2.me/theorems/349a772e-f5e6-5318-b69d-da6baa919573
-- title:
--   Comap Maximal Ideal Eq Origin
-- statement:
--   Definitions and structural lemmas for Comap Maximal Ideal Eq Origin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapMaximalIdealEqOrigin.lean

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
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
noncomputable section
namespace GlobalTheory.KeyOriginBC
section Poly
variable {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁)
def PolyOver (_f : A →+* A₁) : Type := A₁[X]
instance : CommRing (PolyOver f) := inferInstanceAs (CommRing A₁[X])
instance : Algebra A[X] (PolyOver f) := (Polynomial.mapRingHom f).toAlgebra
instance : Algebra A₁[X] (PolyOver f) := inferInstanceAs (Algebra A₁[X] A₁[X])
instance : Algebra A₁ (PolyOver f) := inferInstanceAs (Algebra A₁ A₁[X])
instance : IsScalarTower A₁ A₁[X] (PolyOver f) := inferInstanceAs (IsScalarTower A₁ A₁[X] A₁[X])
instance : SMulCommClass A[X] A₁[X] (PolyOver f) where
  smul_comm a b c := mul_left_comm (G := A₁[X]) (Polynomial.map f a) b c
instance : SMulCommClass A[X] A₁ (PolyOver f) where
  smul_comm a b c := mul_smul_comm (β := A₁[X]) b (Polynomial.map f a) c
variable (EA : Type) [CommRing EA] [Algebra A[X] EA]
abbrev Ext : Type := PolyOver f ⊗[A[X]] EA
example : Algebra A₁[X] (Ext f EA) := inferInstance
example : Algebra A₁ (Ext f EA) := inferInstance
example : IsScalarTower A₁ A₁[X] (Ext f EA) := inferInstance
instance [Algebra.Etale A[X] EA] : Algebra.Etale A₁[X] (Ext f EA) :=
  inferInstanceAs (Algebra.Etale (PolyOver f) (PolyOver f ⊗[A[X]] EA))
def inclE : EA →+* Ext f EA := (Algebra.TensorProduct.includeRight : EA →ₐ[A[X]] Ext f EA).toRingHom
theorem inclE_apply (x : EA) : inclE f EA x = (1 : PolyOver f) ⊗ₜ[A[X]] x := rfl
def lift {S : Type} [CommRing S] (u : A₁[X] →+* S) (v : EA →+* S)
    (huv : u.comp (Polynomial.mapRingHom f) = v.comp (algebraMap A[X] EA)) : Ext f EA →+* S :=
  letI : Algebra A[X] S := (v.comp (algebraMap A[X] EA)).toAlgebra
  (Algebra.TensorProduct.productMap
    (⟨(u : PolyOver f →+* S), fun r => by
        show u (Polynomial.map f r) = v (algebraMap A[X] EA r)
        exact congrArg (fun w : A[X] →+* S => w r) huv⟩ : PolyOver f →ₐ[A[X]] S)
    (⟨v, fun _ => rfl⟩ : EA →ₐ[A[X]] S)).toRingHom
theorem lift_tmul {S : Type} [CommRing S] (u : A₁[X] →+* S) (v : EA →+* S)
    (huv : u.comp (Polynomial.mapRingHom f) = v.comp (algebraMap A[X] EA)) (p : PolyOver f) (x : EA) :
    lift f EA u v huv (p ⊗ₜ[A[X]] x) = u p * v x := by
  simp [lift, Algebra.TensorProduct.productMap_apply_tmul]
  rfl
theorem algebraMap_ext (a : A₁) :
    algebraMap A₁ (Ext f EA) a = ((show PolyOver f from Polynomial.C a) ⊗ₜ[A[X]] (1 : EA) : Ext f EA) := rfl
end Poly
section Over
variable {B B₁ : Type} [CommRing B] [CommRing B₁] (β : B →+* B₁)
def Over (_β : B →+* B₁) : Type := B₁
instance : CommRing (Over β) := inferInstanceAs (CommRing B₁)
instance : Algebra B (Over β) := β.toAlgebra
variable (D : Type) [CommRing D] [Algebra B D]
abbrev BC : Type := Over β ⊗[B] D
def bcAct' (q : ℕ) (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)) :
    Multiplicative (ZMod q) →* (BC β D ≃ₐ[Over β] BC β D) where
  toFun g := Algebra.TensorProduct.congr (AlgEquiv.refl : Over β ≃ₐ[Over β] Over β) (act g)
  map_one' := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => simp [Algebra.TensorProduct.congr_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' g h := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => simp [Algebra.TensorProduct.congr_apply, AlgEquiv.mul_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
instance : Algebra B₁ (BC β D) := inferInstanceAs (Algebra (Over β) (Over β ⊗[B] D))
def bcAct (q : ℕ) (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)) :
    Multiplicative (ZMod q) →* (BC β D ≃ₐ[B₁] BC β D) := bcAct' β D q act
def inclD : D →+* BC β D := (Algebra.TensorProduct.includeRight : D →ₐ[B] BC β D).toRingHom
end Over
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
section Datum
variable {T O : Type} [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
variable {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
variable (EA : Type) [CommRing EA] [Algebra A[X] EA] (QA : Ideal EA) [QA.IsPrime]
  (jA : Localization.AtPrime QA →+* O)
def glue (hcomp : i₁.comp f = i)
    (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i)) : Ext f EA →+* O :=
  lift f EA ((algebraMap T[X] O).comp (Polynomial.mapRingHom i₁))
    (jA.comp (algebraMap EA (Localization.AtPrime QA))) (by
      rw [RingHom.comp_assoc, Polynomial.mapRingHom_comp, hcomp, RingHom.comp_assoc,
        ← IsScalarTower.algebraMap_eq, hj])
variable (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
theorem glue_tmul (p : PolyOver f) (x : EA) :
    glue f i i₁ EA QA jA hcomp hj (p ⊗ₜ[A[X]] x) =
      algebraMap T[X] O (Polynomial.map i₁ p) * jA (algebraMap EA (Localization.AtPrime QA) x) := by
  simp [glue, lift_tmul]
  rfl
theorem glue_algebraMap (a : A₁) :
    glue f i i₁ EA QA jA hcomp hj (algebraMap A₁ (Ext f EA) a) = algebraMap T O (i₁ a) := by
  rw [algebraMap_ext, glue_tmul]
  simp [IsScalarTower.algebraMap_apply T T[X] O]
theorem glue_inclE (x : EA) :
    glue f i i₁ EA QA jA hcomp hj (inclE f EA x) = jA (algebraMap EA (Localization.AtPrime QA) x) := by
  rw [inclE_apply, glue_tmul]
  change algebraMap T[X] O (Polynomial.map i₁ (1 : A₁[X])) * _ = _
  simp
def ideal₁ : Ideal (Ext f EA) := (maximalIdeal O).comap (glue f i i₁ EA QA jA hcomp hj)
instance : (ideal₁ f i i₁ EA QA jA hcomp hj).IsPrime := Ideal.comap_isPrime _ _
abbrev Loc₁ : Type := Localization.AtPrime (ideal₁ f i i₁ EA QA jA hcomp hj)
def locMap : Loc₁ f i i₁ EA QA jA hcomp hj →+* O :=
  IsLocalization.lift (M := (ideal₁ f i i₁ EA QA jA hcomp hj).primeCompl)
    (g := glue f i i₁ EA QA jA hcomp hj) (fun y => by
      by_contra h
      exact y.2 (IsLocalRing.mem_maximalIdeal _ |>.2 h))
theorem locMap_algebraMap (x : Ext f EA) :
    locMap f i i₁ EA QA jA hcomp hj (algebraMap (Ext f EA) (Loc₁ f i i₁ EA QA jA hcomp hj) x) =
      glue f i i₁ EA QA jA hcomp hj x := by
  simp [locMap, IsLocalization.lift_eq]
theorem locMap_algebraMap_base (a : A₁) :
    locMap f i i₁ EA QA jA hcomp hj (algebraMap A₁ (Loc₁ f i i₁ EA QA jA hcomp hj) a) =
      algebraMap T O (i₁ a) := by
  rw [IsScalarTower.algebraMap_apply A₁ (Ext f EA), locMap_algebraMap, glue_algebraMap]
def fibMap [IsDomain T] [Nontrivial A₁] (hi₁ : Function.Injective i₁) :
    GlobalTheory.LocAcyc.GenFib A₁ (Loc₁ f i i₁ EA QA jA hcomp hj) →+* GlobalTheory.LocAcyc.GenFib T O :=
  IsLocalization.lift
    (M := Algebra.algebraMapSubmonoid (Loc₁ f i i₁ EA QA jA hcomp hj) (nonZeroDivisors A₁))
    (g := (algebraMap O (GlobalTheory.LocAcyc.GenFib T O)).comp (locMap f i i₁ EA QA jA hcomp hj)) (by
      rintro ⟨_, a, ha, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, locMap_algebraMap_base]
      have h0 : i₁ a ≠ 0 := by
        rw [← map_zero i₁]; exact fun h => nonZeroDivisors.ne_zero ha (hi₁ h)
      exact IsLocalization.map_units (GlobalTheory.LocAcyc.GenFib T O)
        (⟨algebraMap T O (i₁ a), i₁ a, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩ :
          Algebra.algebraMapSubmonoid O (nonZeroDivisors T)))
end Datum
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
section Datum2
variable {T O : Type} [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
variable {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
variable (EA : Type) [CommRing EA] [Algebra A[X] EA] [Algebra A EA] [IsScalarTower A A[X] EA]
  (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
variable (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
def locBC : Localization.AtPrime QA →+* Loc₁ f i i₁ EA QA jA hcomp hj :=
  IsLocalization.lift (M := QA.primeCompl)
    (g := (algebraMap (Ext f EA) (Loc₁ f i i₁ EA QA jA hcomp hj)).comp (inclE f EA)) (fun y => by
      have hu : IsUnit (glue f i i₁ EA QA jA hcomp hj (inclE f EA y)) := by
        rw [glue_inclE]
        exact (IsLocalization.map_units (Localization.AtPrime QA) y).map jA
      have hz : inclE f EA y ∈ (ideal₁ f i i₁ EA QA jA hcomp hj).primeCompl :=
        fun hy => (IsLocalRing.mem_maximalIdeal _ |>.1 hy) hu
      exact IsLocalization.map_units (Loc₁ f i i₁ EA QA jA hcomp hj) ⟨_, hz⟩)
theorem locBC_algebraMap (x : EA) :
    locBC f i i₁ EA QA jA hcomp hj (algebraMap EA (Localization.AtPrime QA) x) =
      algebraMap (Ext f EA) (Loc₁ f i i₁ EA QA jA hcomp hj) (inclE f EA x) := by
  simp [locBC, IsLocalization.lift_eq]
theorem inclE_algebraMap_base (a : A) :
    inclE f EA (algebraMap A EA a) = algebraMap A₁ (Ext f EA) (f a) := by
  rw [IsScalarTower.algebraMap_apply A A[X] EA]
  have h1 : inclE f EA (algebraMap A[X] EA (algebraMap A A[X] a)) =
      algebraMap A[X] (Ext f EA) (algebraMap A A[X] a) :=
    (Algebra.TensorProduct.includeRight : EA →ₐ[A[X]] Ext f EA).commutes _
  rw [h1, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
  congr 1
  show Polynomial.map f (Polynomial.C a) = Polynomial.C (f a)
  simp
theorem locBC_algebraMap_base (a : A) :
    locBC f i i₁ EA QA jA hcomp hj (algebraMap A (Localization.AtPrime QA) a) =
      algebraMap A₁ (Loc₁ f i i₁ EA QA jA hcomp hj) (f a) := by
  rw [IsScalarTower.algebraMap_apply A EA (Localization.AtPrime QA), locBC_algebraMap,
    inclE_algebraMap_base, ← IsScalarTower.algebraMap_apply]
end Datum2
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
section Datum3
variable {T O : Type} [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O] [Algebra T[X] O]
  [IsScalarTower T T[X] O]
variable {A A₁ : Type} [CommRing A] [CommRing A₁] (f : A →+* A₁) (i : A →+* T) (i₁ : A₁ →+* T)
variable (EA : Type) [CommRing EA] [Algebra A[X] EA] [Algebra A EA] [IsScalarTower A A[X] EA]
  (QA : Ideal EA) [QA.IsPrime] (jA : Localization.AtPrime QA →+* O)
variable (hcomp : i₁.comp f = i)
  (hj : jA.comp (algebraMap A[X] (Localization.AtPrime QA)) =
      (algebraMap T[X] O).comp (Polynomial.mapRingHom i))
def fibBC [Nontrivial A] [IsDomain A₁] (hf : Function.Injective f) :
    GlobalTheory.LocAcyc.GenFib A (Localization.AtPrime QA) →+*
      GlobalTheory.LocAcyc.GenFib A₁ (Loc₁ f i i₁ EA QA jA hcomp hj) :=
  IsLocalization.lift
    (M := Algebra.algebraMapSubmonoid (Localization.AtPrime QA) (nonZeroDivisors A))
    (g := (algebraMap (Loc₁ f i i₁ EA QA jA hcomp hj)
      (GlobalTheory.LocAcyc.GenFib A₁ (Loc₁ f i i₁ EA QA jA hcomp hj))).comp
        (locBC f i i₁ EA QA jA hcomp hj)) (by
      rintro ⟨_, a, ha, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, locBC_algebraMap_base]
      have h0 : f a ≠ 0 := by
        rw [← map_zero f]; exact fun h => nonZeroDivisors.ne_zero ha (hf h)
      exact IsLocalization.map_units (GlobalTheory.LocAcyc.GenFib A₁ (Loc₁ f i i₁ EA QA jA hcomp hj))
        (⟨algebraMap A₁ _ (f a), f a, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩ :
          Algebra.algebraMapSubmonoid (Loc₁ f i i₁ EA QA jA hcomp hj) (nonZeroDivisors A₁)))
def reduce (ρ : Localization.AtPrime QA →+* A)
    (hρA : ρ.comp (algebraMap A (Localization.AtPrime QA)) = RingHom.id A)
    (hρX : ρ (algebraMap A[X] (Localization.AtPrime QA) Polynomial.X) = 0) : Ext f EA →+* A₁ :=
  lift f EA (Polynomial.evalRingHom 0) (f.comp (ρ.comp (algebraMap EA (Localization.AtPrime QA)))) (by
    apply Polynomial.ringHom_ext
    · intro a
      have h1 : algebraMap EA (Localization.AtPrime QA) (algebraMap A[X] EA (Polynomial.C a)) =
          algebraMap A (Localization.AtPrime QA) a := by
        rw [show (Polynomial.C a : A[X]) = algebraMap A A[X] a from rfl,
          ← IsScalarTower.algebraMap_apply A A[X] EA, ← IsScalarTower.algebraMap_apply]
      have h2 := congrArg (fun w => w a) hρA
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] at h2
      simp [h1, h2]
    · have h1 : algebraMap EA (Localization.AtPrime QA) (algebraMap A[X] EA Polynomial.X) =
          algebraMap A[X] (Localization.AtPrime QA) Polynomial.X := by
        rw [← IsScalarTower.algebraMap_apply]
      simp [h1, hρX])
def reduceLoc (ρ : Localization.AtPrime QA →+* A)
    (hρA : ρ.comp (algebraMap A (Localization.AtPrime QA)) = RingHom.id A)
    (hρX : ρ (algebraMap A[X] (Localization.AtPrime QA) Polynomial.X) = 0)
    (hunit : ∀ y : (ideal₁ f i i₁ EA QA jA hcomp hj).primeCompl,
      IsUnit (reduce f EA QA ρ hρA hρX y)) : Loc₁ f i i₁ EA QA jA hcomp hj →+* A₁ :=
  IsLocalization.lift hunit
end Datum3
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
end GlobalTheory.KeyOriginBC


