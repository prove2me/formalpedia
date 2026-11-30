-- Prove2me | Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:36:18.815319+00:00
-- url     : https://prove2.me/theorems/61bd9d2d-c0f5-536b-9b7d-13a6b72e218d
-- title:
--   Idx Step
-- statement:
--   Definitions and structural lemmas for Idx Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Theorems.hex_43.hex_b4.Thm_PI_LocMassTypW_kv_inv
import Theorems.hex_57.hex_f3.Thm_PI_LocMassTypW_kv_lat
import Theorems.hex_9f.hex_66.Thm_PI_LocMassTypW_kv_mul
import Theorems.hex_53.hex_fe.Thm_PI_LocMassTypW_kv_one
import Theorems.hex_50.hex_11.Thm_PI_LocMassTypW_locF_act
import Theorems.hex_08.hex_29.Thm_PI_LocMassTypW_oev_add
import Theorems.hex_42.hex_df.Thm_PI_LocMassTypW_oev_neg
import Theorems.hex_c6.hex_8a.Thm_PI_LocMassTypW_oev_zero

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
def IdxHyp {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P : Frame E n r) (Λ : Set (Fin n → E))
    (T : F) (μS0 : Measure (S0 (Fv F v) σ J P)) : Prop :=
  StdHyp σ J ψ ∧ P.IsStd σ J T ∧ IsSDLoc σ J v Λ ∧ UnramAt (E := E) v ∧
    g.Prime ∧ (g : 𝓞 F) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal = g ∧ etaV (E := E) v = 1 ∧
    IsPrim v Λ (locF v (ratTup (Fv F v) (F0 P))) ∧ LocMassOrdW.IsLatLoc v Λ ∧ μS0.IsHaarMeasure ∧
    (μS0 (stabilizerCompact σ J v Λ P)).toReal ≠ 0
def UOgS {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (g r : ℕ) : AddSubgroup (UIdx r → Fv F v ⊗[F] E) where
  carrier := UOg (E := E) v g r
  zero_mem' := fun p => by rw [Pi.zero_apply, mul_zero]; exact oev_zero v
  add_mem' := fun ha hb p => by rw [Pi.add_apply, mul_add]; exact oev_add v (ha p) (hb p)
  neg_mem' := fun ha p => by rw [Pi.neg_apply, mul_neg]; exact oev_neg v (ha p)
def CongruenceSubgroupLift : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P : Frame E n r) (Λ : Set (Fin n → E))
    (T : F) (μS0 : Measure (S0 (Fv F v) σ J P)),
    IdxHyp σ J ψ v g P Λ T μS0 → K1 σ J v Λ g P ⊆ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v
def KUnip1 : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P : Frame E n r) (Λ : Set (Fin n → E))
    (T : F) (μS0 : Measure (S0 (Fv F v) σ J P)),
    IdxHyp σ J ψ v g P Λ T μS0 → ∀ u ∈ UO (E := E) v r,
    ∃ s ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v, ∀ b, lin (Fv F v) σ J s (ratV (F := F) (Fv F v) (F0 P b)) =
      ∑ a, uMat v u a b • ratV (F := F) (Fv F v) (F0 P a)
def CongruenceSubgroupMeasurable : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (g : ℕ) (P : Frame E n r) (Λ : Set (Fin n → E))
    (T : F) (μS0 : Measure (S0 (Fv F v) σ J P)),
    IdxHyp σ J ψ v g P Λ T μS0 → MeasurableSet (K1 σ J v Λ g P)
def MeasUOg : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (r g : ℕ), g.Prime → MeasurableSet (UOg (E := E) v g r)
def CountUOg : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (r g : ℕ), g.Prime →
    Countable ((UIdx r → Fv F v ⊗[F] E) ⧸ UOgS (E := E) v g r)
section Prf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
def principalCongruenceSubgroupAlt (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (Λ : Set (Fin n → E)) {r : ℕ} (g : ℕ) (P : Frame E n r) : Subgroup (HA (Fv F v) σ J) where
  carrier := K1 σ J v Λ g P
  one_mem' := ⟨kv_one, fun b => ⟨0, Submodule.zero_mem _, by rw [one_smul, sub_self, smul_zero]⟩⟩
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨kv_mul ha hc, fun b => ?_⟩
    obtain ⟨z, hz, hze⟩ := ha' b
    obtain ⟨z', hz', hz'e⟩ := hc' b
    refine ⟨lin (Fv F v) σ J a z' + z, Submodule.add_mem _ (kv_lat ha hz') hz, ?_⟩
    rw [locF_act] at hze hz'e ⊢
    have e : lin (Fv F v) σ J (a * c) (locF v (ratTup (Fv F v) (F0 P)) b) - locF v (ratTup (Fv F v) (F0 P)) b =
        lin (Fv F v) σ J a (lin (Fv F v) σ J c (locF v (ratTup (Fv F v) (F0 P)) b) -
          locF v (ratTup (Fv F v) (F0 P)) b) +
        (lin (Fv F v) σ J a (locF v (ratTup (Fv F v) (F0 P)) b) - locF v (ratTup (Fv F v) (F0 P)) b) := by
      rw [lin_mul, map_sub]; abel
    rw [e, hz'e, hze, map_smul, smul_add]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨kv_inv ha, fun b => ?_⟩
    obtain ⟨z, hz, hze⟩ := ha' b
    refine ⟨-lin (Fv F v) σ J a⁻¹ z, Submodule.neg_mem _ (kv_lat (kv_inv ha) hz), ?_⟩
    rw [locF_act] at hze ⊢
    have e : lin (Fv F v) σ J a⁻¹ (locF v (ratTup (Fv F v) (F0 P)) b) - locF v (ratTup (Fv F v) (F0 P)) b =
        -lin (Fv F v) σ J a⁻¹ (lin (Fv F v) σ J a (locF v (ratTup (Fv F v) (F0 P)) b) -
          locF v (ratTup (Fv F v) (F0 P)) b) := by
      rw [map_sub, lin_inv_lin]; abel
    rw [e, hze, map_smul, smul_neg]
def phi (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (Λ : Set (Fin n → E)) {r : ℕ} (g : ℕ) (P : Frame E n r) (x : HA (Fv F v) σ J) :
    UIdx r → Fv F v ⊗[F] E :=
  if h : ∃ u ∈ UO (E := E) v r, Cong σ J v Λ g P x u then h.choose else 0
end Prf
end PI.LocMassTypW


