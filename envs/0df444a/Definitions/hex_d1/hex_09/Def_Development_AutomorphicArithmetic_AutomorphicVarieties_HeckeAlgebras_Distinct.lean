-- Prove2me | Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T19:15:26.267473+00:00
-- url     : https://prove2.me/theorems/d109ef9a-4265-5c1e-bc90-5228bace9b87
-- title:
--   Distinct
-- statement:
--   Definitions and structural lemmas for Distinct, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/Distinct.lean

import Definitions.hex_a0.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CsdSsOfFull
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Definitions.hex_19.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_DivMono
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_61.hex_73.Thm_UpperTheory_V_Hi_glAx
import Theorems.hex_57.hex_16.Thm_UpperTheory_V_Hi_piAx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial ValuativeRel
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Hi
section Lin
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
def glIwa : Iwa (GL (Fin n) k) := (glData k n).toIwa (glAx k n)
def piIwa {σ : Type} [Finite σ] {G : σ → Type} [∀ v, Group (G v)] (I : ∀ v, Iwa (G v)) : Iwa (∀ v, G v) :=
  (piData I).toIwa (piAx σ G I)
variable {k n}
abbrev PS (ω : Fin n → kˣ →* ℂˣ) := prinSeries fun i => ω i * absPow k (((n : ℂ) - 1) / 2)
def psEig (ω : Fin n → kˣ →* ℂˣ) (j : ℕ) : ℂ :=
  ∏ i ∈ Finset.univ.filter fun i : Fin n => (i : ℕ) < j, (ω i (unif k) : ℂ) * ((Nat.card 𝓀[k] : ℂ) ^ (i : ℕ))⁻¹
def IsInvOn (φ : (glIwa k n).T →* ℂˣ) (ω : Fin n → kˣ →* ℂˣ) : Prop := ∀ i (y : Uo k), φ (eT k n i y) = (ω i y)⁻¹
def Distinct {C : Type} [Monoid C] (φ : (glIwa k n).T →* C) : Prop := ∀ i j, i ≠ j → ∃ y, φ (eT k n i y) ≠ φ (eT k n j y)
def invPart {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (c : ℕ)
    (φ : (glIwa k n).T →* ℂˣ) : Submodule ℂ V :=
  ⨅ j : ℕ, ((glIwa k n).eig π c φ).map ((glIwa k n).uOp π (glIwa k n).z ^ j)
def sphOp {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] (π : Representation A (GL (Fin n) k) V) (j : ℕ) :
    Module.End A V := dc π (KO k (Fin n)) (KO k (Fin n)) (al k n j)
end Lin
def heckePol {A : Type} [CommRing A] (n q : ℕ) (a : ℕ → A) : A[X] :=
  ∑ j ∈ Finset.range (n + 1), C ((-1) ^ j * (q : A) ^ (j * (j - 1) / 2) * a j) * X ^ (n - j)
section Gal
variable {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
def algPow (w : HeightOneSpectrum (𝓞 L)) (h : (L →+* Qbar l) → ℤ) (y : w.adicCompletion L) : Qbar l :=
  ∏ᶠ j : {j : w.adicCompletion L →+* Qbar l // Continuous j}, j.1 y ^ h (j.1.comp (algebraMap L (w.adicCompletion L)))
variable (L l n) in

abbrev Wt : Type := (L →+* Qbar l) → DomWeight n
omit [NumberField L] in

def lowW (lam : Wt L l n) (j : Fin n) (τ : L →+* Qbar l) : ℤ := (lam τ).w j.rev
omit [NumberField L] in

def htW (lam : Wt L l n) (j : Fin n) (τ : L →+* Qbar l) : ℤ := lowW lam j τ + (j : ℕ)
variable (ι : Qbar l ≃+* ℂ) {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 L)} (h : IsPlaceOver A w)
def DRat (r : Dec (F := L) A →* GL (Fin n) (Qbar l)) (HT : (L →+* Qbar l) → Multiset ℤ) (P : Weil h → ℂ[X]) : Prop :=
  ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l L Ω (Dec (F := L) A) O)
    (hj : GlobalTheory.Pst.Induces Bw), IsdRAt (Loc.PP l) Bw r ∧
      (∀ (τ : L →+* Qbar l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' →
        IsJumpsAt (Loc.PP l) Bw r τ (HT τ)) ∧
      ∀ s, (wdAt (Loc.PP l) ι Bw h hj r).charPol s = P s
def AtL (r : Dec (F := L) A →* GL (Fin n) (Qbar l)) (lam : Wt L l n) (σ : SmIrr (GL (Fin n) (w.adicCompletion L))) : Prop :=
  ∀ ω : Fin n → (w.adicCompletion L)ˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) →
    (∀ i j, i ≠ j → ∃ y : Uo (w.adicCompletion L), ω i y ≠ ω j y) → Nonempty (σ.ρ.Equiv (PS ω)) →
  ∀ rc, IsRec h rc → Lev.AbW (rc (algNorm σ)) → DRat ι h r (fun τ => Finset.univ.val.map fun j => htW lam j τ) fun s => (rc (algNorm σ)).charPol s
omit [NumberField L] [IsAlgClosure L Ω] in
variable (A) in

def PotCrys (r : Dec (F := L) A →* GL (Fin n) (Qbar l)) : Prop :=
  ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l L Ω (Dec (F := L) A) O),
    GlobalTheory.Pst.Induces Bw → IsPotCrysAt (Loc.PP l) Bw r
variable {h} in

def OnArt {C : Type} [Monoid C] (a : Weil h →* (w.adicCompletion L)ˣ) (ψ : Dec (F := L) A →* C)
    (S : Set (w.adicCompletion L)ˣ) (f : (w.adicCompletion L)ˣ → C) : Prop :=
  ∀ (s : Weil h) (g : Dec (F := L) A), (g : G L Ω) = (s : G L Ω) → a s ∈ S → ψ g = f (a s)
variable {h} in

structure OrdChar (a : Weil h →* (w.adicCompletion L)ˣ) (ω : (w.adicCompletion L)ˣ →* ℂˣ) (hh : (L →+* Qbar l) → ℤ)
    (ψ : Dec (F := L) A →* (Qbar l)ˣ) : Prop where
  smooth : IsSmoothChar ω
  cont : Continuous ψ
  val : OnArt a ((Units.coeHom _).comp ψ) Set.univ fun x => ι.symm (ω x) * algPow w (-hh) (x : w.adicCompletion L)
def IsTypeWD (χ : Fin n → Ine (F := L) A →* ℂˣ) (x : WD h) : Prop :=
  ∃ b : WDRep h (Fin n → ℂ), WD.mk b = x ∧ b.N = 0 ∧
    ∀ s : ↥(Ine (F := L) A), b.ρ (ineIncl h s) = Matrix.toLin' (Matrix.diagonal fun i => (χ i s : ℂ))
end Gal
def OrdFlag : Prop :=
  ∀ (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ∀ (ι : Qbar l ≃+* ℂ) (n : ℕ) (w : HeightOneSpectrum (𝓞 L)), ((l : ℕ) : 𝓞 L) ∈ w.asIdeal →
    ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion L)ˣ), IsLocalArtin h a →
    ∀ (r : Dec (F := L) A →* GL (Fin n) (Qbar l)), Continuous r →
    ∀ (hh : Fin n → (L →+* Qbar l) → ℤ), (∀ τ, StrictMono fun j => hh j τ) →
    ∀ (ω : Fin n → (w.adicCompletion L)ˣ →* ℂˣ) (ψ : Fin n → Dec (F := L) A →* (Qbar l)ˣ),
      (∀ j, OrdChar ι a (ω j) (hh j) (ψ j)) → (∀ i j, i ≠ j → ∃ y : Uo (w.adicCompletion L), ω i y ≠ ω j y) →
      DRat ι h r (fun τ => Finset.univ.val.map fun j => hh j τ) (fun s => ∏ j, (X - C (ω j (a s) : ℂ))) →
      W.HasFlag r ψ ∧ PotCrys A r
def FlagWD : Prop :=
  ∀ (L Ω : Type) [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 →
    ∀ (ι : Qbar l ≃+* ℂ) (n : ℕ) (w : HeightOneSpectrum (𝓞 L)), ((l : ℕ) : 𝓞 L) ∈ w.asIdeal →
    ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion L)ˣ), IsLocalArtin h a →
    ∀ (r : Dec (F := L) A →* GL (Fin n) (Qbar l)), Continuous r →
    ∀ (hh : Fin n → (L →+* Qbar l) → ℤ) (ω : Fin n → (w.adicCompletion L)ˣ →* ℂˣ)
      (ψ : Fin n → Dec (F := L) A →* (Qbar l)ˣ), (∀ j, OrdChar ι a (ω j) (hh j) (ψ j)) → W.HasFlag r ψ →
      ∀ HT P, DRat ι h r HT P → DRat ι h r (fun τ => Finset.univ.val.map fun j => hh j τ) fun s => ∏ j, (X - C (ω j (a s) : ℂ))
end UpperTheory.V.Hi


