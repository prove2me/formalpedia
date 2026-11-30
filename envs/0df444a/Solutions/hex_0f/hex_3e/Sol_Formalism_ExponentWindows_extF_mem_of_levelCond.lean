-- Prove2me | solution 1 for Formalism.ExponentWindows.extF_mem_of_levelCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:24:40.003016+00:00
-- url     : https://prove2.me/submissions/58efe288-ee8b-41e8-bc4c-44f772c09e00

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_22.hex_5f.Thm_Formalism_ExponentWindows_extF_cst
import Theorems.hex_95.hex_4c.Thm_Formalism_ExponentWindows_mem_span_pow_of_uniformizer_mul
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {r : ℕ} (φ : (Fin r → O) →ₗ[O] O)
    {q Λ R : PowerSeries O} {H bb dd : ℕ} {kk : Kind} {V : Submodule O (Fin r → O)}
    (hq : UnitDist ϖ dd q) (hΛ : Λ = q ^ H * R) (hkb : kk = Kind.up → bb ≤ H)
    {y : Fin r → PowerSeries O} {d : Fin r → O} {k : ℕ}
    (h : LevelCond ϖ q H bb kk V (PowerSeries.C (ϖ ^ k) • y - Λ • cst d)) :
    extF φ y ∈ Ideal.span {q ^ (if kk = Kind.up then H - bb else H)} := by
  subst hΛ
  cases kk with
  | thin =>
    obtain ⟨N, z, hz⟩ := h
    have e := congrArg (extF φ) hz
    simp only [map_smul, map_sub, extF_cst, smul_eq_mul] at e
    rw [if_neg (by decide)]
    apply mem_span_pow_of_uniformizer_mul O ϖ hϖ dd q hq _ (N + k)
    rw [Ideal.mem_span_singleton]
    exact ⟨extF φ z + PowerSeries.C (ϖ ^ N) * R * PowerSeries.C (φ d), by
      rw [pow_add, map_mul]; linear_combination e⟩
  | up =>
    obtain ⟨N, c, z, hc, hz⟩ := h
    have e := congrArg (extF φ) hz
    simp only [map_smul, map_sub, map_add, extF_cst, smul_eq_mul] at e
    rw [if_pos rfl]
    have hH : q ^ H = q ^ (H - bb) * q ^ bb := by rw [← pow_add, Nat.sub_add_cancel (hkb rfl)]
    apply mem_span_pow_of_uniformizer_mul O ϖ hϖ dd q hq _ (N + k)
    rw [Ideal.mem_span_singleton]
    exact ⟨extF φ c + q ^ bb * (extF φ z + PowerSeries.C (ϖ ^ N) * R * PowerSeries.C (φ d)), by
      rw [pow_add, map_mul]
      linear_combination e + (extF φ z + PowerSeries.C (ϖ ^ N) * R * PowerSeries.C (φ d)) * hH⟩
  | down =>
    obtain ⟨N, c, z, hc, hz⟩ := h
    have e := congrArg (extF φ) hz
    simp only [map_smul, map_sub, map_add, extF_cst, smul_eq_mul] at e
    rw [if_neg (by decide)]
    apply mem_span_pow_of_uniformizer_mul O ϖ hϖ dd q hq _ (N + k)
    rw [Ideal.mem_span_singleton]
    exact ⟨extF φ c + q ^ bb * extF φ z + PowerSeries.C (ϖ ^ N) * R * PowerSeries.C (φ d), by
      rw [pow_add, map_mul]; linear_combination e⟩
end Formalism.ExponentWindows
