-- Prove2me | solution 1 for GlobalTheory.MirTower.lintegral_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:22:28.190384+00:00
-- url     : https://prove2.me/submissions/e0f12585-b1a5-4688-b156-cbc4298395a8

import Mathlib
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalMirabolicMovingRowToLast
import Definitions.hex_90.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLattice
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotientStatement
import Definitions.hex_b7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetLIntegralAverageAbelianQuotientStatement
import Definitions.hex_61.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralMulConjEqOfLintegral
import Theorems.hex_e4.hex_24.Thm_GlobalTheory_MirTower_secondCountable_GA
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_MirTower_good_left_mirU
import Theorems.hex_a6.hex_52.Thm_GlobalTheory_MirTower_lintegral_step
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_80.hex_72.Thm_GlobalTheory_CuspGeneric_whit_succ
import Theorems.hex_18.hex_fa.Thm_GlobalTheory_CuspRep_Generic_good_colT
import Theorems.hex_46.hex_59.Thm_GlobalTheory_MirTower_discrete_of_le_range
import Theorems.hex_eb.hex_23.Thm_GlobalTheory_MirTower_mirU_mono
import Theorems.hex_3e.hex_05.Thm_GlobalTheory_countable_of_discrete_subgroup
import Theorems.hex_fe.hex_54.Thm_GlobalTheory_exists_isFundamentalDomain_subgroup
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.MirTower
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
variable [MeasurableSpace (GA E a)] [BorelSpace (GA E a)] (μ : Measure (GA E a)) [SFinite μ] [μ.IsMulLeftInvariant]
namespace GlobalTheory.MirTower
theorem _root_.solution (hψ : StdPsi ψ) {m : ℕ} (hm : m < a ∨ m = 0) {𝓕 𝓕' : Set (GA E a)}
    (h𝓕 : IsFundamentalDomain (ratMirU E a m) 𝓕 μ) (h𝓕' : IsFundamentalDomain (ratMirU E a 0) 𝓕' μ)
    (w : GA E a → ℝ≥0∞) (hw : Measurable w) (hwΓ : ∀ γ ∈ mirU E a m, ∀ g, w (ratGL E a γ * g) = w g)
    (hwU : ∀ k, 0 < k → ∀ (y : UnipotentBlockColumnIndex a k k → Ad E) g, w (blkU y * g) = w g)
    {f : GA E a → ℂ} (hf : Good ψ m f) :
    ∫⁻ g in 𝓕, ‖f g‖ₑ ^ 2 * w g ∂μ = ∫⁻ g in 𝓕', ‖whit ψ m f g‖ₑ ^ 2 * w g ∂μ := by
  haveI := secondCountable_GA (E := E) (a := a)
  haveI : ∀ n, DiscreteTopology (ratMirU E a n) := fun n => discrete_of_le_range (Subgroup.map_le_range _ _)
  induction m generalizing f 𝓕 with
  | zero =>
    haveI : Countable (ratMirU E a 0) := GlobalTheory.countable_of_discrete_subgroup _
    haveI : SMulInvariantMeasure (ratMirU E a 0) (GA E a) μ := ⟨fun γ s _ => measure_preimage_mul μ (γ : GA E a) s⟩
    refine h𝓕.setLIntegral_eq h𝓕' _ ?_
    rintro ⟨_, γ, hγ, rfl⟩ g
    change ‖f (ratGL E a γ * g)‖ₑ ^ 2 * w (ratGL E a γ * g) = _
    rw [good_left_mirU hψ hf hγ, hwΓ γ hγ]
  | succ m ih =>
    have h1 : m + 1 < a := by omega
    obtain ⟨D, -, -, hD⟩ := GlobalTheory.exists_isFundamentalDomain_subgroup (ratMirU E a m)
    rw [lintegral_step μ hψ h1 h𝓕 (hD μ) w hw hwΓ (fun k hk => hwU k (by omega)) hf, whit_succ]
    exact ih (Or.inl (by omega)) (hD μ) (fun γ hγ => hwΓ γ (mirU_mono (Nat.le_succ m) hγ))
      (GlobalTheory.CuspRep.Generic.good_colT hψ h1 hf)
end GlobalTheory.MirTower
