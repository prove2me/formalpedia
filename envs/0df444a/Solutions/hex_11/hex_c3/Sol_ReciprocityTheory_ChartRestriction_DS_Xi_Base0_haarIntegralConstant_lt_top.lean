-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.Base0.haarIntegralConstant_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:06:37.268241+00:00
-- url     : https://prove2.me/submissions/97c9e91a-4140-4cd9-bd9c-00c8ce10b441

import Definitions.hex_14.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_FixedUnitaryApplyFixedIndexRight
import Definitions.hex_3f.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HalfLeNormOneSub
import Definitions.hex_d2.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_NormFixedUnitaryEntryLeOne
import Theorems.hex_8f.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_continuous_tW
import Theorems.hex_a6.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_measurable_PsiF
import Theorems.hex_2c.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_ae_mem_fixedUnitary
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot
import Theorems.hex_20.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_fixedUnitary_apply_fixedIndex_left
import Theorems.hex_a6.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_fixedUnitary_conjTranspose_mem
import Theorems.hex_23.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_fixedUnitary_projection_identities
import Theorems.hex_c3.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_lint_Bset_lt_top
import Theorems.hex_fa.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_measurableSet_Bset
import Theorems.hex_fc.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_mp_unitary
import Theorems.hex_d2.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_tW_mulVec
import Theorems.hex_cb.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_volume_Bset_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
namespace ReciprocityTheory.ChartRestriction.DS.Xi.Base0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
private lemma iW_ne_iK' (hk : 1 ≤ k) : iW k ≠ iK k := by
  intro h
  have h' := congrArg Fin.val h
  simp [iW, iK, wI] at h'
  omega
private lemma nnnorm_one_sub_star_div_real_eq (z : ℂ) (t : ℝ) :
    ‖1 - star z / (t : ℂ)‖₊ = ‖1 - z / (t : ℂ)‖₊ := by
  have e : (1 : ℂ) - star z / (t : ℂ) = star (1 - z / (t : ℂ)) := by
    simp [star_div₀, Complex.conj_ofReal]
  rw [e, nnnorm_star]
end ReciprocityTheory.ChartRestriction.DS.Xi.Base0
end
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.Base0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Xi.Base0
theorem _root_.solution (hk : 1 ≤ k) {ν : Measure (Mt k 0)} (hν : IsHaarOn (U0 k) ν) (hνf : ν Set.univ < ∞)
    {s : ℝ} (hs : 0 ≤ s) (hsk : s < k) : C0 k s ν < ∞ := by
  classical
  have : IsFiniteMeasure ν := ⟨hνf⟩
  have hpq : iW k ≠ iK k := iW_ne_iK' hk
  have hcard : Fintype.card (Fin (2 * 0 + k + 1)) = k + 1 := by simp
  have hL := lint_Bset_lt_top hpq hcard hk hs hsk
  have hB0 := volume_Bset_ne_zero hpq hcard
  have hBm : MeasurableSet (Bset (iK k) : Set (Fin (2 * 0 + k + 1) → ℂ)) := measurableSet_Bset _

  let G : (Fin (2 * 0 + k + 1) → ℂ) → Mt k 0 → ℝ≥0∞ := fun x h =>
    (‖1 - ((Matrix.of h)ᴴ *ᵥ x) (iW k) / (tW (iK k) x : ℂ)‖₊ : ℝ≥0∞) ^ (-s)

  have hrot : ∀ x ∈ Bset (iK k), ∫⁻ h, G x h ∂ν = C0 k s ν := by
    intro x hx
    have ht : (1 : ℝ) / 2 ≤ tW (iK k) x := hx.1
    set c : ℂ := (tW (iK k) x : ℂ) with hcdef
    have hc : c ≠ 0 := by
      rw [hcdef]
      exact_mod_cast (ne_of_gt (by linarith : (0 : ℝ) < tW (iK k) x))
    have hvc : tW (iK k) x ^ 2 = Complex.normSq c := by
      rw [hcdef, Complex.normSq_ofReal]
      ring
    have hφ : Measurable fun z : ℂ => (‖1 - z / c‖₊ : ℝ≥0∞) ^ (-s) :=
      ((measurable_const.sub (measurable_id.div_const c)).nnnorm.coe_nnreal_ennreal).pow_const (-s)
    have hr := rot hk hν hφ x c hc hvc
    show ∫⁻ h, (fun z : ℂ => (‖1 - z / c‖₊ : ℝ≥0∞) ^ (-s)) (((Matrix.of h)ᴴ *ᵥ x) (iW k)) ∂ν = C0 k s ν
    rw [hr, C0]
    refine lintegral_congr fun h => ?_
    have hsc : star c = c := by rw [hcdef]; exact Complex.conj_ofReal _
    rw [hsc, mul_div_cancel_left₀ _ hc]
    have e : (1 : ℂ) - star (h (iW k) (iW k)) = star (1 - h (iW k) (iW k)) := by simp
    rw [e, nnnorm_star]

  have hinner : ∀ᵐ h ∂ν, ∫⁻ x in Bset (iK k), G x h = ∫⁻ x in Bset (iK k), PsiF (iW k) (iK k) s x := by
    filter_upwards [ae_mem_fixedUnitary hν] with h hh
    have hA : (Matrix.of h)ᴴ ∈ U0 k := fixedUnitary_conjTranspose_mem hh
    have hu := (fixedUnitary_projection_identities hA).1
    have htw := tW_mulVec hu (fixedUnitary_apply_fixedIndex_left hA)
    have hmp := mp_unitary _ hu
    have hpre : (fun x => (Matrix.of h)ᴴ *ᵥ x) ⁻¹' Bset (iK k) = Bset (iK k) := by
      ext x
      simp only [Set.mem_preimage, Bset, Set.mem_ofPred_eq, (htw x).1, (htw x).2]
    have hpt : ∀ x, G x h = PsiF (iW k) (iK k) s ((Matrix.of h)ᴴ *ᵥ x) := by
      intro x
      simp only [G, PsiF, (htw x).1]
      rw [nnnorm_one_sub_star_div_real_eq]
    simp only [hpt]
    rw [← hmp.setLIntegral_comp_preimage hBm (measurable_PsiF _ _ _), hpre]
  have hcont : Continuous fun p : (Fin (2 * 0 + k + 1) → ℂ) × Mt k 0 =>
      ((Matrix.of p.2)ᴴ *ᵥ p.1) (iW k) := by
    have h2 : Continuous fun p : (Fin (2 * 0 + k + 1) → ℂ) × Mt k 0 => (Matrix.of p.2 : Mat k 0) :=
      continuous_snd
    exact (continuous_apply _).comp (h2.matrix_conjTranspose.matrix_mulVec continuous_fst)
  have hden : Measurable fun p : (Fin (2 * 0 + k + 1) → ℂ) × Mt k 0 => (tW (iK k) p.1 : ℂ) :=
    (Complex.continuous_ofReal.comp ((continuous_tW (iK k)).comp continuous_fst)).measurable
  have hmeas : Measurable (Function.uncurry G) :=
    ((measurable_const.sub (hcont.measurable.div hden)).nnnorm.coe_nnreal_ennreal).pow_const (-s)
  have hswap := lintegral_lintegral_swap
    (hmeas.aemeasurable : AEMeasurable (Function.uncurry G) ((volume.restrict (Bset (iK k))).prod ν))
  have h1 : ∫⁻ x in Bset (iK k), ∫⁻ h, G x h ∂ν = C0 k s ν * volume (Bset (iK k)) := by
    rw [setLIntegral_congr_fun hBm hrot, lintegral_const, Measure.restrict_apply_univ]
  have h2 : ∫⁻ h, (∫⁻ x in Bset (iK k), G x h) ∂ν = (∫⁻ x in Bset (iK k), PsiF (iW k) (iK k) s x) * ν Set.univ := by
    rw [lintegral_congr_ae hinner, lintegral_const]
  have hfin : C0 k s ν * volume (Bset (iK k)) < ∞ := by
    rw [← h1, hswap, h2]
    exact ENNReal.mul_lt_top hL hνf
  rcases ENNReal.mul_lt_top_iff.1 hfin with h | h | h
  · exact h.1
  · rw [h]
    exact ENNReal.zero_lt_top
  · exact absurd h hB0
end ReciprocityTheory.ChartRestriction.DS.Xi.Base0
