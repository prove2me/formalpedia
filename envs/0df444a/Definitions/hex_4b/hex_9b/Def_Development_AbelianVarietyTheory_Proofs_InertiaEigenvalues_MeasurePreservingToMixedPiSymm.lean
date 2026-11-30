-- Prove2me | Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:41:17.984405+00:00
-- url     : https://prove2.me/theorems/4b9bb289-651f-59a5-80a1-5e5e040d6a5d
-- title:
--   Measure Preserving To Mixed Pi Symm
-- statement:
--   Definitions and structural lemmas for Measure Preserving To Mixed Pi Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurePreservingToMixedPiSymm.lean

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaPoisson
open NumberField MeasureTheory Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.CuspRep
open GroundTheory.Automorphic.GJGlobal.Modulus
open scoped NumberField.AdeleRing nonZeroDivisors SchwartzMap FourierTransform ContDiff Classical ENNReal
section General
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end General
section Complex
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
def toMixedRing : Cinf E ≃+* mixedEmbedding.mixedSpace E :=
  (infEq E).trans (InfiniteAdeleRing.ringEquiv_mixedSpace E)
theorem toMixedRing_snd (x : Cinf E) (w : {w : InfinitePlace E // w.IsComplex}) :
    (toMixedRing E x).2 w = x w.1 :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w.1)).apply_symm_apply (x w.1)
theorem isEmpty_isReal : IsEmpty {w : InfinitePlace E // w.IsReal} :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
def toMixed : Cinf E ≃L[ℝ] mixedEmbedding.mixedSpace E :=
  LinearEquiv.toContinuousLinearEquiv
    { (toMixedRing E).toAddEquiv with
      map_smul' := fun r x => Prod.ext (funext fun w => ((isEmpty_isReal E).false w).elim)
        (funext fun w => (toMixedRing_snd E _ w).trans (congrArg (r • ·) (toMixedRing_snd E x w).symm)) }
def placeEquiv : {w : InfinitePlace E // w.IsComplex} ≃ InfinitePlace E :=
  Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex
variable (n : ℕ)
def toMixedPi : (Fin n → Cinf E) ≃L[ℝ] (Fin n → mixedEmbedding.mixedSpace E) :=
  ContinuousLinearEquiv.piCongrRight fun _ => toMixed E
def infMeasure : Measure (Fin n → Cinf E) :=
  (2 ^ (Fintype.card (InfinitePlace E) * n) : ℝ≥0∞) • volume
variable {E n}
def infFourier (f : (Fin n → Cinf E) → ℂ) (u : Fin n → Cinf E) : ℂ :=
  ∫ x, f x * (𝐞 (-∑ i, ∑ w, 2 * (x i w * u i w).re) : ℂ) ∂infMeasure E n
def toMixedSch (f : 𝓢(Fin n → Cinf E, ℂ)) : 𝓢(Fin n → mixedEmbedding.mixedSpace E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toMixedPi E n).symm f
omit [IsTotallyComplex E] in

def latt (n : ℕ) (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : Set (Fin n → Af E) := {z | ∀ i, z i ∈ idealFiniteAdeles J}
def thetaFn (f : (Fin n → Cinf E) → ℂ) (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin n → Af E)
    (y : Fin n → Ad E) : ℂ :=
  f (fun i => pInf E (y i)) * (latt n J).indicator 1 ((fun i => pFin E (y i)) - η)
omit [IsTotallyComplex E] in
variable (E) in

def differentUnit : (FractionalIdeal (𝓞 E)⁰ E)ˣ :=
  FractionalIdeal.mk0 E ⟨differentIdeal ℤ (𝓞 E), mem_nonZeroDivisors_of_ne_zero (differentIdeal_ne_bot (A := ℤ))⟩
end Complex
end GlobalTheory.ThetaPoisson


