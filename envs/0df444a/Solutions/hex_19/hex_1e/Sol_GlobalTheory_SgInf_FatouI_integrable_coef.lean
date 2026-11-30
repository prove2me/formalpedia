-- Prove2me | solution 1 for GlobalTheory.SgInf.FatouI.integrable_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:35:12.162157+00:00
-- url     : https://prove2.me/submissions/93677669-0b70-4b32-8a0a-8f7aba707df9

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSidedStatement
import Definitions.hex_35.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFolnerOverlapAverageTendstoFormStatement
import Definitions.hex_65.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqIintLeLiminfStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_42.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBesselStatement
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroupStatement
import Definitions.hex_dd.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHsNormSqDoubleCosetLeFatou
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.FatouI
variable {k r : ℕ}
namespace GlobalTheory.SgInf.FatouI
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Mat k r → (H →L[ℂ] H)) (hσ : IsURepOn (GG k r) σ) {S : Set (Mat k r)} (hS : IsClosedSub k r S)
    {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ) {a C : ℝ} (hfin : normInt μ a < ⊤) (u v : H)
    (hC : ∀ g ∈ GG k r, ‖coef σ u v g‖ ≤ C * opn g ^ (-a)) :
    Integrable (fun p : Mt k r => coef σ u v (Matrix.of p)) μ := by
  have hae : ∀ᵐ p ∂μ, (Matrix.of p : Mat k r) ∈ S := hμ.2.2.1
  have hSm : MeasurableSet {p : Mt k r | (Matrix.of p : Mat k r) ∈ S} :=
    IsClosed.measurableSet (α := Mt k r) hS.2.1
  refine ⟨?_, ?_⟩
  · have hc : ContinuousOn (fun p : Mt k r => coef σ u v (Matrix.of p))
        {p : Mt k r | (Matrix.of p : Mat k r) ∈ S} :=
      ContinuousOn.inner (𝕜 := ℂ) continuousOn_const ((hσ.2.2 u).mono hS.1)
    have := hc.aestronglyMeasurable (μ := μ) hSm
    rwa [Measure.restrict_eq_self_of_ae_mem (s := {p : Mt k r | (Matrix.of p : Mat k r) ∈ S}) hae] at this
  · refine lt_of_le_of_lt (b := ∫⁻ x, ENNReal.ofReal C * ENNReal.ofReal (opn (Matrix.of x) ^ (-a)) ∂μ)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [hae] with p hp
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg (opn_nonneg _) _), ← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hC _ (hS.1 hp))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
end GlobalTheory.SgInf.FatouI
