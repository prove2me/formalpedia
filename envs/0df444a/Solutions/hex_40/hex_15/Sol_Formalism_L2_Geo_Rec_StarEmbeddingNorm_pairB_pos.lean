-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.pairB_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:50:06.44462+00:00
-- url     : https://prove2.me/submissions/b1947594-a5f6-4a48-9b2b-6a830feeabb0

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_67.hex_49.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_tau_frame
import Theorems.hex_76.hex_8f.Thm_Formalism_L2_Geo_Rec_TraceQuadraticBound_trace_nonneg
import Theorems.hex_34.hex_35.Thm_Formalism_L2_Geo_Rec_TraceQuadraticBound_trace_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
noncomputable section
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
attribute [local instance] starE
variable {D : D7} {n : ℕ}
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution (χ : Matrix (Fin n) (Fin n) D.host.E) (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det)
    (b : Formalism.MainNotions.WeightFamilies.BForm D n) (hb : ∀ τ, (b τ).PosSemidef) (hb0 : b ≠ 0) :
    0 < Formalism.MainNotions.WeightFamilies.pairB D χ b := by
  choose Y hY hYu _ using tau_frame χ Xf hfr hXf
  obtain ⟨τ0, hτ0⟩ := Function.ne_iff.1 hb0
  have hp : ∀ τ, 0 ≤ (Matrix.trace (b τ * χ.map (DV.tauEmb D τ))).re := by
    intro τ; rw [← hY τ]; exact TraceQuadraticBound.trace_nonneg (hb τ) (Y τ)
  have hp0 : 0 < (Matrix.trace (b τ0 * χ.map (DV.tauEmb D τ0))).re := by
    rw [← hY τ0]; exact TraceQuadraticBound.trace_pos (hb τ0) hτ0 (Y τ0) (hYu τ0)
  unfold Formalism.MainNotions.WeightFamilies.pairB
  exact lt_of_lt_of_le hp0 (Finset.single_le_sum (fun τ _ => hp τ) (Finset.mem_univ τ0))
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
