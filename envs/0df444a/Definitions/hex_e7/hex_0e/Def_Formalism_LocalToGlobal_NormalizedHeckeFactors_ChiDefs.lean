-- Prove2me | Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:19.335253+00:00
-- url     : https://prove2.me/theorems/e70e5423-cc6b-576f-89aa-8160b1facb5e
-- title:
--   Chi Defs
-- statement:
--   Definitions and structural lemmas for Chi Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ChiDefs.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
namespace Formalism.L2.NC
section hecke
variable {E : Type} [Field E] [NumberField E]
@[ext]
structure HC (E : Type) [Field E] [NumberField E] where
  χ : (AdeleRing (𝓞 E) E)ˣ →* ℂˣ
  cont : Continuous χ
  triv : ∀ a : Eˣ, χ (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom a) = 1
instance : Mul (HC E) where
  mul χ ψ := ⟨χ.χ * ψ.χ, χ.cont.mul ψ.cont, fun a => by rw [MonoidHom.mul_apply, χ.triv a, ψ.triv a, one_mul]⟩
instance : Inv (HC E) where
  inv χ := ⟨χ.χ⁻¹, χ.cont.inv, fun a => by rw [MonoidHom.inv_apply, χ.triv a, inv_one]⟩
instance : One (HC E) where
  one := ⟨1, continuous_const, fun _ => rfl⟩
open scoped Classical in

def locM (P : HeightOneSpectrum (𝓞 E)) : P.adicCompletion E →* AdeleRing (𝓞 E) E where
  toFun x := ((1 : InfiniteAdeleRing E),
    (RestrictedProduct.mulSingle (fun v : HeightOneSpectrum (𝓞 E) => v.adicCompletionIntegers E) P x :
      FiniteAdeleRing (𝓞 E) E))
  map_one' := by
    show ((1 : InfiniteAdeleRing E), _) = ((1 : InfiniteAdeleRing E), (1 : FiniteAdeleRing (𝓞 E) E))
    rw [RestrictedProduct.mulSingle_one]
    rfl
  map_mul' x y := by
    show ((1 : InfiniteAdeleRing E), _) = ((1 : InfiniteAdeleRing E) * 1, _ * _)
    rw [RestrictedProduct.mulSingle_mul, mul_one]
    rfl
def HC.At (χ : HC E) (P : HeightOneSpectrum (𝓞 E)) (α : ℂ) : Prop :=
  (∀ u : (P.adicCompletion E)ˣ, Valued.v (u : P.adicCompletion E) = 1 → χ.χ (Units.map (locM P) u) = 1) ∧
    ∀ ϖ : (P.adicCompletion E)ˣ, Valued.v (ϖ : P.adicCompletion E) = WithZero.exp (-1 : ℤ) →
      ((χ.χ (Units.map (locM P) ϖ) : ℂˣ) : ℂ) = α
open scoped Classical in

def locInf (v : InfinitePlace E) : v.Completion →* AdeleRing (𝓞 E) E where
  toFun x := ((Pi.mulSingle v x : InfiniteAdeleRing E), (1 : FiniteAdeleRing (𝓞 E) E))
  map_one' := by
    show ((Pi.mulSingle v (1 : v.Completion) : InfiniteAdeleRing E), (1 : FiniteAdeleRing (𝓞 E) E)) =
      ((1 : InfiniteAdeleRing E), (1 : FiniteAdeleRing (𝓞 E) E))
    rw [Pi.mulSingle_one]
    rfl
  map_mul' x y := by
    show ((Pi.mulSingle v (x * y) : InfiniteAdeleRing E), (1 : FiniteAdeleRing (𝓞 E) E)) =
      ((Pi.mulSingle v x : InfiniteAdeleRing E) * Pi.mulSingle v y, (1 : FiniteAdeleRing (𝓞 E) E) * 1)
    rw [Pi.mulSingle_mul, mul_one]
def HC.Unr (χ : HC E) (P : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ u : (P.adicCompletion E)ˣ, Valued.v (u : P.adicCompletion E) = 1 → χ.χ (Units.map (locM P) u) = 1
def HC.IsUnitArg (χ : HC E) (τ : E →+* ℂ) : Prop :=
  ∀ f : (InfinitePlace.mk τ).Completion →+* ℂ, Continuous f → (∀ x : E, f (x : (InfinitePlace.mk τ).Completion) = τ x) →
    ∀ z : ((InfinitePlace.mk τ).Completion)ˣ,
      ((χ.χ (Units.map (locInf (InfinitePlace.mk τ)) z) : ℂˣ) : ℂ) = f z / (‖f z‖ : ℂ)
def HC.FinOrd (χ : HC E) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ x, χ.χ x ^ n = 1
end hecke
section read
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def Read {A K L : Type} [CommRing A] [CommRing K] [CommRing L] (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
    (φ : G E Ω →* Aˣ) (rd : A →+* K) (eL : L →+* K) (embC : L →+* ℂ) (χ : HC E) (w : ℤ) : Prop :=
  ∃ B : Finset (HeightOneSpectrum (𝓞 E)), ∀ P ∉ B, ∃ α : ℂ, χ.At P α ∧ ∃ x : L,
    embC x = α⁻¹ * (Real.sqrt (normV P) : ℂ) ^ w ∧
    ∀ σ : G E Ω, IsFrob (F := E) (pl P) (normV P) σ → rd (φ σ : A) = eL x
abbrev ReadC {A : Type} [CommRing A] (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω) (φ : G E Ω →* Aˣ)
    (rd : A →+* ℂ) (χ : HC E) (w : ℤ) : Prop :=
  Read pl φ rd (RingHom.id ℂ) (RingHom.id ℂ) χ w
variable (E Ω) in

def cycU (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] : G E Ω →* Oˣ :=
  (Units.map (algebraMap ℤ_[l] O).toMonoidHom).comp (cycZ E Ω l)
def CycFrob (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω) (l : ℕ) [Fact l.Prime] : Prop :=
  ∀ P : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∉ P.asIdeal → ∀ σ : G E Ω, IsFrob (F := E) (pl P) (normV P) σ →
    ((cycZ E Ω l σ : ℤ_[l]ˣ) : ℤ_[l]) = (normV P : ℤ_[l])
end read
section rcg
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
def UnrOut {A : Type} [Group A] (φ : G E Ω →* A) (Q : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ v, v ∉ Q → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, φ σ = 1
def IsRcgChar (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) {A : Type} [CommGroup A]
    (φ : G E Ω →* A) : Prop :=
  Finite A ∧ (∀ x : A, ∃ n : ℕ, x ^ (l ^ n) = 1) ∧ IsOpen (φ.ker : Set (G E Ω)) ∧ AntiHom c φ ∧ UnrOut φ Q
def rcgKer (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : Subgroup (G E Ω) where
  carrier := {g | ∀ (A : Type) [CommGroup A] (φ : G E Ω →* A), IsRcgChar c l Q φ → φ g = 1}
  one_mem' := fun A _ φ _ => map_one φ
  mul_mem' := fun {a b} ha hb A _ φ h => by rw [map_mul, ha A φ h, hb A φ h, one_mul]
  inv_mem' := fun {a} ha A _ φ h => by rw [map_inv, ha A φ h, inv_one]
theorem mem_rcgKer {c : Ω ≃+* Ω} {l : ℕ} {Q : Set (HeightOneSpectrum (𝓞 E))} {g : G E Ω} :
    g ∈ rcgKer c l Q ↔ ∀ (A : Type) [CommGroup A] (φ : G E Ω →* A), IsRcgChar c l Q φ → φ g = 1 := Iff.rfl
instance rcgKer_normal (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : (rcgKer c l Q).Normal where
  conj_mem g hg h A _ φ hφ := by
    rw [map_mul, map_mul, hg A φ hφ, mul_one, map_inv, mul_inv_cancel]
abbrev RCGGal (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : Type :=
  G E Ω ⧸ rcgKer c l Q
def artGal (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : G E Ω →* RCGGal c l Q :=
  QuotientGroup.mk' _
def RcgOpen (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ [IsAlgClosure E Ω], 0 < l → Q.Finite → (∀ v ∈ Q, ((l : ℕ) : 𝓞 E) ∉ v.asIdeal) →
    IsOpen ((rcgKer c l Q : Subgroup (G E Ω)) : Set (G E Ω))
instance rcgGal_comm (c : Ω ≃+* Ω) (l : ℕ) (Q : Set (HeightOneSpectrum (𝓞 E))) : CommGroup (RCGGal c l Q) :=
  { (inferInstance : Group (RCGGal c l Q)) with
    mul_comm := fun x y => by
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      refine mem_rcgKer.2 fun A _ φ _ => ?_
      rw [map_mul, map_inv, map_mul, map_mul, mul_comm (φ b) (φ a), inv_mul_cancel] }
theorem rcgKer_mono (c : Ω ≃+* Ω) (l : ℕ) {Q Q' : Set (HeightOneSpectrum (𝓞 E))} (h : Q' ⊆ Q) :
    rcgKer c l Q ≤ rcgKer c l Q' := fun _ hg =>
  mem_rcgKer.2 fun A _ φ hφ => (mem_rcgKer.1 hg) A φ
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, fun v hv => hφ.2.2.2.2 v (fun h' => hv (h h'))⟩
def resGal (c : Ω ≃+* Ω) (l : ℕ) {Q Q' : Set (HeightOneSpectrum (𝓞 E))} (h : Q' ⊆ Q) :
    RCGGal c l Q →* RCGGal c l Q' :=
  QuotientGroup.map _ _ (MonoidHom.id _) (fun _ hg => rcgKer_mono c l h hg)
end rcg
end Formalism.L2.NC


