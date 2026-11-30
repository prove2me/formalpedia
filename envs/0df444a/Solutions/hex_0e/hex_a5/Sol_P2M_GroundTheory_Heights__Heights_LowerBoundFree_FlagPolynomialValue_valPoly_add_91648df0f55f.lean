-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_add_91648df0f55f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:41:48.228977+00:00
-- url     : https://prove2.me/submissions/da615354-a97c-46bb-97b0-c14e22722a92

import Mathlib
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_dd.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagPolyValue
import Theorems.hex_97.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_add_2f0a77fa72a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
theorem _root_.solution {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} {σ : Type} {P P' : MvPolynomial σ Ω}
    {Q Q' : MvPolynomial σ ℂ} (h : ValPoly y z P Q) (h' : ValPoly y z P' Q') :
    ValPoly y z (P + P') (Q + Q') := fun μ => by
  rw [coeff_add, coeff_add]; exact isValueAt_add (h μ) (h' μ)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
