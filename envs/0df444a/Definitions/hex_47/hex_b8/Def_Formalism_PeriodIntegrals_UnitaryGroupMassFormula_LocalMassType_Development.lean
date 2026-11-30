-- Prove2me | Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:56:22.446485+00:00
-- url     : https://prove2.me/theorems/47b83432-d93d-4a05-9806-5c3adf59d278
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/Development.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
def K1 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (Λ : Set (Fin n → E)) {r : ℕ} (g : ℕ) (P : Frame E n r) : Set (HA (Fv F v) σ J) :=
  {k | k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v ∧ ∀ a, ∃ y ∈ latLoc (E := E) v Λ,
    locF v (k • ratTup (Fv F v) (F0 P)) a - locF v (ratTup (Fv F v) (F0 P)) a =
      sc (E := E) v (g : Fv F v) • y}
def UOg {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (g r : ℕ) : Set (UIdx r → Fv F v ⊗[F] E) :=
  {x | ∀ p, sc (E := E) v ((alp v r p.1.1)⁻¹ * alp v r p.1.2 * (g : Fv F v)⁻¹) * x p ∈ OEv (E := E) v}
def stabilizerCompact {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (Λ : Set (Fin n → E)) {r : ℕ} (P : Frame E n r) : Set (S0 (Fv F v) σ J P) :=
  Subtype.val ⁻¹' Formalism.L2.SG.TypedSets.Kv σ J Λ v
def StepOm : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P P' : Frame E n r) (Λ : Set (Fin n → E))
    (T T' : F) (κ : HA (Fv F v) σ J) (μG : Measure (HA (Fv F v) σ J))
    (μS0 : Measure (S0 (Fv F v) σ J P)) (μS0' : Measure (S0 (Fv F v) σ J P')),
    StdHyp σ J ψ → P.IsStd σ J T → P'.IsStd σ J T' → IsSDLoc σ J v Λ → UnramAt (E := E) v →
    g.Prime → (g : 𝓞 F) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g → etaV (E := E) v = 1 →
    κ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v →
    (∀ a, ∃ y ∈ latLoc (E := E) v Λ,
      locF v (κ • ratTup (Fv F v) (F0 P')) a - locF v (ratTup (Fv F v) (F0 P)) a =
        sc (E := E) v (g : Fv F v) • y) →
    μG.IsHaarMeasure →
    μS0.IsHaarMeasure → IsCompatLoc σ J v (F0 P) μG μS0 (omAt σ J ψ v (TFl σ J v P)) →
    μS0'.IsHaarMeasure → IsCompatLoc σ J v (F0 P') μG μS0' (omAt σ J ψ v (TFl σ J v P')) →
    IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P))) → IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P'))) →
    LocMassOrdW.IsLatLoc v Λ →
    (μS0 (stabilizerCompact σ J v Λ P)).toReal ≠ 0 → (μS0' (stabilizerCompact σ J v Λ P')).toReal ≠ 0 →
    Mv σ J ψ v (TFl σ J v P) (TFl σ J v P') (OmTyp v Λ g r) *
        ((μS0 (stabilizerCompact σ J v Λ P)).toReal * (μS0' (stabilizerCompact σ J v Λ P')).toReal) =
      (μG (Formalism.L2.SG.TypedSets.Kv σ J Λ v)).toReal * (μG (K1 σ J v Λ g P)).toReal
def StepU : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ),
    StdHyp σ J ψ → g.Prime → (g : 𝓞 F) ∈ v.asIdeal →
    volU (E := E) ψ v (deepCongruenceVolume v g r) =
      (sdE (E := E) ψ v (UIdx r) (UO v r)).toReal * (sdE (E := E) ψ v (UIdx r) (UOg (E := E) v g r)).toReal
def StepIdx : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P : Frame E n r) (Λ : Set (Fin n → E))
    (T : F) (μG : Measure (HA (Fv F v) σ J)) (μS0 : Measure (S0 (Fv F v) σ J P)),
    StdHyp σ J ψ → P.IsStd σ J T → IsSDLoc σ J v Λ → UnramAt (E := E) v →
    g.Prime → (g : 𝓞 F) ∈ v.asIdeal → Ideal.absNorm v.asIdeal = g → etaV (E := E) v = 1 →
    IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P))) → μG.IsHaarMeasure → LocMassOrdW.IsLatLoc v Λ →
    μS0.IsHaarMeasure → (μS0 (stabilizerCompact σ J v Λ P)).toReal ≠ 0 →
    (μG (Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v)).toReal *
        (sdE (E := E) ψ v (UIdx r) (UOg (E := E) v g r)).toReal =
      (μG (K1 σ J v Λ g P)).toReal * (sdE (E := E) ψ v (UIdx r) (UO v r)).toReal
def StepPos : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ),
    StdHyp σ J ψ → g.Prime → (g : 𝓞 F) ∈ v.asIdeal →
    (sdE (E := E) ψ v (UIdx r) (UO v r)).toReal ≠ 0 →
      (sdE (E := E) ψ v (UIdx r) (UOg (E := E) v g r)).toReal ≠ 0
def NonDegT : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (P : Frame E n r) (Λ : Set (Fin n → E))
    (μG : Measure (HA (Fv F v) σ J)) (μS : Measure (Ssub (Fv F v) σ J P))
    (μS0 : Measure (S0 (Fv F v) σ J P)),
    LocMassOrdW.FrameHyp σ J ψ v P Λ μG μS μS0 1 →
    (LocMassOrdW.IsLatLoc v Λ ∧ (μS0 (stabilizerCompact σ J v Λ P)).toReal ≠ 0) ∨
      ((μS0 (stabilizerCompact σ J v Λ P)).toReal = 0 ∧ omAt σ J ψ v (TFl σ J v P) (LocMassOrdW.primSet v Λ r) = 0)
def LatOfGlob : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (Λ : Set (Fin n → E)),
    (∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) →
    LocMassOrdW.IsLatLoc v Λ
end PI.LocMassTypW


