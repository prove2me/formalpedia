-- Prove2me | Definitions.hex_34.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OmMeas
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OmMeas
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:01.103318+00:00
-- url     : https://prove2.me/theorems/34405fcb-a1d0-5918-94dd-5f00daaa300b
-- title:
--   Om Meas
-- statement:
--   Definitions and structural lemmas for Om Meas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/OmMeas.lean

import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_a7.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_RightKDef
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
open scoped TensorProduct
def OmHyp {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P P' : Frame E n r) (Λ : Set (Fin n → E))
    (T T' : F) (κ : HA (Fv F v) σ J) (μG : Measure (HA (Fv F v) σ J))
    (μS0 : Measure (S0 (Fv F v) σ J P)) (μS0' : Measure (S0 (Fv F v) σ J P')) : Prop :=
  StdHyp σ J ψ ∧ P.IsStd σ J T ∧ P'.IsStd σ J T' ∧ IsSDLoc σ J v Λ ∧ UnramAt (E := E) v ∧
    g.Prime ∧ (g : 𝓞 F) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal = g ∧ etaV (E := E) v = 1 ∧
    κ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v ∧
    (∀ a, ∃ y ∈ latLoc (E := E) v Λ,
      locF v (κ • ratTup (Fv F v) (F0 P')) a - locF v (ratTup (Fv F v) (F0 P)) a =
        sc (E := E) v (g : Fv F v) • y) ∧
    μG.IsHaarMeasure ∧
    μS0.IsHaarMeasure ∧ IsCompatLoc σ J v (F0 P) μG μS0 (omAt σ J ψ v (TFl σ J v P)) ∧
    μS0'.IsHaarMeasure ∧ IsCompatLoc σ J v (F0 P') μG μS0' (omAt σ J ψ v (TFl σ J v P')) ∧
    IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P))) ∧ IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P'))) ∧
    LocMassOrdW.IsLatLoc v Λ ∧ (μS0 (stabilizerCompact σ J v Λ P)).toReal ≠ 0 ∧ (μS0' (stabilizerCompact σ J v Λ P')).toReal ≠ 0
def OmMeas : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P P' : Frame E n r) (Λ : Set (Fin n → E))
    (T T' : F) (κ : HA (Fv F v) σ J) (μG : Measure (HA (Fv F v) σ J))
    (μS0 : Measure (S0 (Fv F v) σ J P)) (μS0' : Measure (S0 (Fv F v) σ J P')),
    OmHyp σ J ψ v g P P' Λ T T' κ μG μS0 μS0' →
    MeasurableSet (OmTyp v Λ g r) ∧ MeasurableSet (Formalism.L2.SG.TypedSets.Kv σ J Λ v) ∧
      MeasurableSet (K1 σ J v Λ g P) ∧
      MeasurableSet ((fun c : HA (Fv F v) σ J => c • ratTup (F := F) (Fv F v) (F0 P)) ''
        Formalism.L2.SG.TypedSets.Kv σ J Λ v) ∧
      ∀ k : HA (Fv F v) σ J, MeasurableSet ((fun c : HA (Fv F v) σ J => c • ratTup (F := F) (Fv F v) (F0 P')) ''
        {c | k⁻¹ * c * κ⁻¹ ∈ K1 σ J v Λ g P})
end PI.LocMassTypW


