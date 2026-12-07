-- Prove2me | Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:31:51.912661+00:00
-- url     : https://prove2.me/theorems/d00f05c7-a794-5e61-a50c-af8247ea0d49
-- title:
--   Number Field
-- statement:
--   Definitions and structural lemmas for Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NumberField.lean

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso
import Theorems.hex_2e.hex_9a.Thm_GlobalTheory_AboveL_Near_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_79.hex_fb.Thm_GlobalTheory_Published_IsGoodCMCurve_numberField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
def Fixes {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : Type) [Field K] [Algebra K Ω] (g : G F Ω) : Prop :=
  ∀ x : K, g (algebraMap K Ω x) = algebraMap K Ω x
def fixGrp (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (K : Type) [Field K] [Algebra K Ω] : Subgroup (G F Ω) where
  carrier := {g | Fixes K g}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => by rw [AlgEquiv.mul_apply, hb x, ha x]
  inv_mem' := fun {a} ha x => by
    have := congrArg (a⁻¹ : G F Ω) (ha x)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this
    exact this.symm
structure Good {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (H : Subgroup (G F Ω)) : Prop where
  isOpen : IsOpen (H : Set (G F Ω))
  comm : commutator (G F Ω) ≤ H
  real : ∀ (j : Ω →+* ℂ) (c : G F Ω), (∀ x, j (c x) = starRingEnd ℂ (j x)) → c ∈ H
structure Fld (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  [isCM : IsCMField K]
  [algE : Algebra E K]
  [algΩ : Algebra K Ω]
  [tower : IsScalarTower E K Ω]
  [closure : IsAlgClosure K Ω]
  [abelian : IsAbelianGalois E K]
attribute [instance] Fld.field Fld.numberField Fld.isCM Fld.algE Fld.algΩ Fld.tower Fld.closure Fld.abelian
section
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable (E Ω) in

def Fld.base : Fld E Ω := { K := E }
instance : Inhabited (Fld E Ω) := ⟨Fld.base E Ω⟩
def SplitsIn (Ω : Type) [Field Ω] [Algebra E Ω] (K : Type) [Field K] [Algebra K Ω] (u : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ A : ValuationSubring Ω, IsPlaceOver A u → ∀ g ∈ Dec (F := maximalRealSubfield E) A, Fixes E g ∧ Fixes K g
def Layer (S : Set (HeightOneSpectrum (𝓞 E))) (X Y : Fld E Ω) : Prop :=
  ∃ (_ : Algebra X.K Y.K) (_ : IsScalarTower E X.K Y.K) (_ : IsScalarTower X.K Y.K Ω), IsGalois X.K Y.K ∧
    (Module.finrank X.K Y.K).Prime ∧ ∃ u ∉ S, SplitsIn Ω X.K u ∧
      ∃ A : ValuationSubring Ω, IsPlaceOver A u ∧ ∃ τ ∈ Ine (F := X.K) A, ¬ Fixes Y.K τ
def Tower (S : Set (HeightOneSpectrum (𝓞 E))) (X : Fld E Ω) : Prop :=
  Relation.ReflTransGen (Layer S) (Fld.base E Ω) X
theorem Tower.base (S : Set (HeightOneSpectrum (𝓞 E))) : Tower S (Fld.base E Ω) := Relation.ReflTransGen.refl
def Cuts (X : Fld E Ω) (H : Subgroup (G (maximalRealSubfield E) Ω)) : Prop :=
  ∀ g : G E Ω, Fixes X.K g ↔ AlgEquiv.restrictScalarsHom (maximalRealSubfield E) g ∈ H
end
def FreshChar : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (U : Subgroup (G F Ω)),
    IsOpen (U : Set (G F Ω)) → ∀ T : Set (HeightOneSpectrum (𝓞 F)), T.Finite → ∀ n : ℕ, 0 < n →
    ∃ ψ : G F Ω →* ℂˣ, Good ψ.ker ∧ ψ ^ n = 1 ∧
      (∀ t ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A t → ∀ g ∈ Dec (F := F) A, ψ g = 1) ∧
      ∃ u ∉ T, (normV u).Prime ∧ (∀ A : ValuationSubring Ω, IsPlaceOver A u → Dec (F := F) A ≤ U ∧
          ∃ τ ∈ Ine (F := F) A, orderOf (ψ τ) = n) ∧
        ∀ (t : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A t → ((normV u : ℕ) : 𝓞 F) ∉ t.asIdeal →
          ∀ τ ∈ Ine (F := F) A, ψ τ = 1
def OneLayer : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (p : ℕ), p.Prime →
    ∀ (S : Set (HeightOneSpectrum (𝓞 E))), S.Finite → ∀ T : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), T.Finite →
    ∃ Y : Fld E Ω, Layer S (Fld.base E Ω) Y ∧ Module.finrank E Y.K = p ∧
      Good (fixGrp (maximalRealSubfield E) Ω (maximalRealSubfield Y.K)) ∧
      ∀ t ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A t → ∀ g ∈ Dec (F := maximalRealSubfield E) A,
        Fixes (maximalRealSubfield Y.K) g
def FieldTop : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (H : Subgroup (G (maximalRealSubfield E) Ω)), Good H →
    ∀ (S : Set (HeightOneSpectrum (𝓞 E))), S.Finite → ∀ T : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), T.Finite →
    ∃ X : Fld E Ω, Tower S X ∧ Good (fixGrp (maximalRealSubfield E) Ω (maximalRealSubfield X.K)) ∧ ∀ t ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A t →
      ∀ g ∈ Dec (F := maximalRealSubfield E) A, (Fixes (maximalRealSubfield X.K) g ↔ g ∈ H)
def LocalTop : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (ι : Type) [Finite ι]
    (v : ι → HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (A : ι → ValuationSubring Ω), Function.Injective v →
    (∀ i, IsPlaceOver (A i) (v i)) → ∀ V : ∀ i, Subgroup (Dec (F := maximalRealSubfield E) (A i)),
    (∀ i, IsOpen (V i : Set (Dec (F := maximalRealSubfield E) (A i)))) →
    (∀ i, commutator (Dec (F := maximalRealSubfield E) (A i)) ≤ V i) →
    ∀ T : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), T.Finite → (∀ i, v i ∉ T) →
    ∀ (S : Set (HeightOneSpectrum (𝓞 E))), S.Finite → ∀ N : Subgroup (G E Ω), IsOpen (N : Set (G E Ω)) →
    ∃ X : Fld E Ω, Tower S X ∧ Good (fixGrp (maximalRealSubfield E) Ω (maximalRealSubfield X.K)) ∧
      GlobalTheory.AboveL.SolvDisj X.K N ∧
      (∀ i (g : Dec (F := maximalRealSubfield E) (A i)),
        Fixes (maximalRealSubfield X.K) (g : G (maximalRealSubfield E) Ω) ↔ g ∈ V i) ∧
      ∀ t ∈ T, ∀ B : ValuationSubring Ω, IsPlaceOver B t → ∀ g ∈ Dec (F := maximalRealSubfield E) B,
        Fixes (maximalRealSubfield X.K) g
def UnrTop : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (W : Set (HeightOneSpectrum (𝓞 E))), W.Finite → (∀ w ∈ W, SplitsIn Ω E w) →
    ∀ d : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ℕ, (∀ t, 0 < d t) →
    ∀ T : Set (HeightOneSpectrum (𝓞 E)), T.Finite →
    (∀ w ∈ W, ∀ u ∈ T, w.under (𝓞 (maximalRealSubfield E)) ≠ u.under (𝓞 (maximalRealSubfield E))) →
    ∀ (S : Set (HeightOneSpectrum (𝓞 E))), S.Finite → ∀ N : Subgroup (G E Ω), IsOpen (N : Set (G E Ω)) →
    ∃ X : Fld E Ω, Tower S X ∧ GlobalTheory.AboveL.SolvDisj X.K N ∧
      (∀ w ∈ W, ∀ A : ValuationSubring Ω, IsPlaceOver A w → (∀ τ ∈ Ine (F := E) A, Fixes X.K τ) ∧
        ∀ w' : HeightOneSpectrum (𝓞 X.K), IsPlaceOver A w' →
          normV w' = normV w ^ d (w.under (𝓞 (maximalRealSubfield E)))) ∧
      ∀ u ∈ T, ∀ A : ValuationSubring Ω, IsPlaceOver A u → ∀ g ∈ Dec (F := E) A, Fixes X.K g
def RealSpan : Prop :=
  ∀ (E M Ω F : Type) [Field E] [NumberField E] [IsCMField E] [Field M] [NumberField M] [IsCMField M] [Field Ω] [Field F]
    [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω] [Algebra F Ω] (g : G F Ω),
    Fixes E g → Fixes (maximalRealSubfield M) g → Fixes M g
def StaySplit : Prop :=
  ∀ (E M Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field M] [NumberField M] [IsCMField M] [Field Ω]
    [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω] (A : ValuationSubring Ω),
    ((∀ g ∈ Dec (F := maximalRealSubfield E) A, Fixes E g) → ∀ g ∈ Dec (F := maximalRealSubfield M) A, Fixes M g) ∧
    ((∀ g ∈ Ine (F := maximalRealSubfield E) A, Fixes E g) → ∀ g ∈ Ine (F := maximalRealSubfield M) A, Fixes M g)
def NormRam : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsGalois K M], (Module.finrank K M).Prime →
    ∀ η : HChar K, IsNormChar M η → ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)), IsPlaceOver A v →
    (∃ τ ∈ Ine (F := K) A, ¬ Fixes M τ) → ¬ η.UnrAt v
def NoSelfTwist : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [Field Ω] [Algebra K M]
    [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] [IsGalois K M], (Module.finrank K M).Prime →
    ∀ (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)), IsPlaceOver A v → (∃ τ ∈ Ine (F := K) A, ¬ Fixes M τ) →
    ∀ a : ℕ, 1 ≤ a → ∀ (π : CG K a) (B : Multiset ℂˣ), π.HasSat v B → ∀ η : HChar K, IsNormChar M η → π.twist η ≠ π
def SplitIso : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field Ω] [Algebra K M] [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosure K Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 M)), IsPlaceOver A v → IsPlaceOver A w → (∀ g ∈ Dec (F := K) A, Fixes M g) →
    ∃ i : v.adicCompletion K ≃+* w.adicCompletion M, Continuous i ∧
      (∀ x : K, i (algebraMap K _ x) = algebraMap M _ (algebraMap K M x)) ∧ ∀ x, Valued.v (i x) = Valued.v x
end UpperTheory.Gal.UnramifiedFromSplittingCriterion


