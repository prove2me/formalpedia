-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.Cls_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:12.012858+00:00
-- url     : https://prove2.me/submissions/7b19de13-e3f8-44e6-aee4-f3a64431f617

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_f5.hex_a7.Thm_Formalism_MainNotions_BridgeCPX_smooth_coef
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hP : IsCay ε Hm Pc) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    (w : H) {F : Matrix (Fin n) (Fin n) ℂ → V} (hF : Cls Hm Pc hσ w F) : Formalism.QuantumDeterminants.SmoothOnH Hm F := by
  obtain ⟨ι, _, x', x, c, hx', hx, hF⟩ := hF
  intro g₀ hg₀
  have hs : ∀ i, ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ)) (G : Matrix (Fin n) (Fin n) ℂ → ℂ),
      IsOpen U ∧ cj Pc g₀ ∈ U ∧ ContDiffOn ℝ ∞ G U ∧ ∀ g ∈ U, Formalism.QuantumDeterminants.inUH (Jm ε) g →
        ⟪x' i, σ g (x i)⟫_ℂ = G g := by
    intro i
    obtain ⟨Φ, hΦ, hxi⟩ := hx i
    rw [hxi]
    exact smooth_coef hσ (x' i) w hΦ (cj Pc g₀) (cj_mem hP hg₀)
  choose U G hU hmem hG hagree using hs
  refine ⟨⋂ i, (cjL Pc) ⁻¹' (U i), fun g => ∑ i, G i (cjL Pc g) • c i, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun i => (hU i).preimage (cjL Pc).continuous
  · exact Set.mem_iInter.2 fun i => hmem i
  · apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.smul _ contDiffOn_const
    apply (hG i).comp (cjL Pc).contDiff.contDiffOn
    intro g hg
    exact Set.mem_iInter.1 hg i
  · intro g hg hgU
    rw [hF g hgU]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hagree i (cj Pc g) (Set.mem_iInter.1 hg i) (cj_mem hP hgU)]
    rfl
end Formalism.MainNotions.BridgeCPX
