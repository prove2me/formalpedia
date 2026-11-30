-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesInnerProducts.schurH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:44.024552+00:00
-- url     : https://prove2.me/submissions/5dc364a4-f124-463c-81a9-8da6dd41edea

import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_BridgeCSchur_fdeg_of_DS
import Theorems.hex_b3.hex_af.Thm_Formalism_MainNotions_LeviCoordinates_cayleyEmbedding_measurable
import Theorems.hex_46.hex_be.Thm_Formalism_MainNotions_LeviCoordinates_haar_eq_smul_cayley_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesInnerProducts
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.DiscreteSeriesInnerProducts
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (hσ : IsDSHpk k r ε lam σ)
    {μG : Measure (Mt k r)} (hμ : IsHaarOn (UH (Hpk k r)) μG) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : H,
      Integrable (fun x => ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ) μG ∧
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ ∂μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ) := by
  obtain ⟨P, hP, hDS⟩ := hσ
  have : CompleteSpace H := hDS.1
  obtain ⟨d, hd, hF⟩ := Formalism.MainNotions.BridgeCSchur.fdeg_of_DS _ _ hDS
  obtain ⟨c, hc0, hcT, rfl⟩ := Formalism.MainNotions.LeviCoordinates.haar_eq_smul_cayley_image hP hμ
  have hemb := Formalism.MainNotions.LeviCoordinates.cayleyEmbedding_measurable hP
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hcT
  refine ⟨d / c.toReal, div_pos hd hcpos, fun v w v' w' => ⟨?_, ?_⟩⟩
  · refine Integrable.smul_measure ?_ hcT
    rw [hemb.integrable_map_iff]
    exact (hF v w v' w').1
  · rw [integral_smul_measure, hemb.integral_map]
    have h2 := (hF v w v' w').2
    have h3 : ∫ g, inner ℂ w (σ (Matrix.of (Formalism.MainNotions.LeviCoordinates.cayleyEmbedding P g)) v) *
        star (inner ℂ w' (σ (Matrix.of (Formalism.MainNotions.LeviCoordinates.cayleyEmbedding P g)) v')) ∂(Formalism.REAL.muG ε) =
        inner ℂ v' v * inner ℂ w w' / (d : ℂ) := h2
    rw [h3]
    have hc' : ((c.toReal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
end Formalism.MainNotions.DiscreteSeriesInnerProducts
