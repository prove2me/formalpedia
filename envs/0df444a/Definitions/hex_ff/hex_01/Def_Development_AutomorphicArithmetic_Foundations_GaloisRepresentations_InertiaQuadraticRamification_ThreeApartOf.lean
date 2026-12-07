-- Prove2me | Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:52.981335+00:00
-- url     : https://prove2.me/theorems/ff0141ef-0827-5d7f-9cb1-cf2b2f016814
-- title:
--   Three Apart Of
-- statement:
--   Definitions and structural lemmas for Three Apart Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ThreeApartOf.lean

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_bc.hex_e1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChangeLifts_SplitLift
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal GlobalTheory.UnitaryBC
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
def QuadDisj : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (T : Set (HeightOneSpectrum (𝓞 F)))
    (N : Subgroup (G F Ω)), (∀ u ∉ T, ∀ A : ValuationSubring Ω, IsPlaceOver A u → Ine (F := F) A ≤ N) →
    ∀ Q : QCM F Ω, RamOff T Q → GlobalTheory.AboveL.SolvDisj ↥Q.K N
def AllUnr : Prop :=
  ∀ (Y Ω : Type) [Field Y] [NumberField Y] [Field Ω] [Algebra Y Ω] [IsAlgClosure Y Ω] (T : Set (HeightOneSpectrum (𝓞 Y)))
    (Q : QCM Y Ω), Step1 T Q → ∀ w : HeightOneSpectrum (𝓞 ↥Q.K),
    Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield ↥Q.K)) w.asIdeal
def Double : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (T : Set (HeightOneSpectrum (𝓞 E))) (Q : QCM E Ω), Step0 T Q → ∀ t ∈ T,
    ∃ w₁ w₂ : HeightOneSpectrum (𝓞 ↥Q.K), w₁.under (𝓞 E) = t ∧ w₂.under (𝓞 E) = t ∧ GlobalTheory.Cong.Apart w₁ w₂
def ApartUp : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [IsCMField K] [Field M] [NumberField M] [IsCMField M] [Algebra K M],
    (∀ w₁ w₂ : HeightOneSpectrum (𝓞 M), GlobalTheory.Cong.Apart (w₁.under (𝓞 K)) (w₂.under (𝓞 K)) → GlobalTheory.Cong.Apart w₁ w₂) ∧
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ w : HeightOneSpectrum (𝓞 M), w.under (𝓞 K) = v
def ThreeApart : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (T₁ : Set (HeightOneSpectrum (𝓞 E))) (Q₁ : QCM E Ω), Step0 T₁ Q₁ →
    ∀ (T₂ : Set (HeightOneSpectrum (𝓞 ↥Q₁.K))) (Q₂ : QCM ↥Q₁.K Ω), Step0 T₂ Q₂ → ∀ t ∈ T₁,
    (∀ w : HeightOneSpectrum (𝓞 ↥Q₁.K), w.under (𝓞 E) = t → w ∈ T₂) →
    ∀ (M : Type) [Field M] [NumberField M] [IsCMField M] [Algebra ↥Q₂.K M],
    ∃ w : Fin 3 → HeightOneSpectrum (𝓞 M), (∀ i, (((w i).under (𝓞 ↥Q₂.K)).under (𝓞 ↥Q₁.K)).under (𝓞 E) = t) ∧
      ∀ i j, i ≠ j → GlobalTheory.Cong.Apart (w i) (w j)
def SatSplit : Prop :=
  ∀ (K M Ω : Type) [Field K] [NumberField K] [IsCMField K] [Field M] [NumberField M] [IsCMField M] [Field Ω] [Algebra K M]
    [Algebra K Ω] [Algebra M Ω] [IsScalarTower K M Ω] [IsAlgClosure K Ω] (A : ValuationSubring Ω)
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M)), IsPlaceOver A v → IsPlaceOver A w →
    (∀ g ∈ Dec (F := K) A, Fixes M g) → ∀ (a : ℕ) (π : CuspSub K a) (P : CuspSub M a),
    UpperTheory.CBC.SplitLift (UpperTheory.CBC.Cusp.cx π) (UpperTheory.CBC.Cusp.cx P) → ∀ B, (CG.mk π).HasSat v B → (CG.mk P).HasSat w B
def GoodOf : Prop :=
  ∀ (Y Ω : Type) [Field Y] [NumberField Y] [IsCMField Y] [Field Ω] [Algebra Y Ω] [IsAlgClosure Y Ω] (l a : ℕ)
    (π : CuspSub Y a) (T : Set (HeightOneSpectrum (𝓞 Y))),
    (∀ u ∉ T, ((l : ℕ) : 𝓞 Y) ∉ u.asIdeal ∧ ∃ B, (CG.mk π).HasSat u B) → ∀ Q : QCM Y Ω, Step1 T Q →
    ∀ P : CuspSub ↥Q.K a, UpperTheory.CBC.SplitLift (UpperTheory.CBC.Cusp.cx π) (UpperTheory.CBC.Cusp.cx P) → GlobalTheory.GalCut.Good l P
end UpperTheory.Gal.UnramifiedFromSplittingCriterion


