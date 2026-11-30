-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_ratio_mem_b4515ca356c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:16.731647+00:00
-- url     : https://prove2.me/submissions/548b66ef-11ab-4b0a-8164-e9e3a42ab8b9

import Mathlib
import Definitions.hex_a6.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsPointVertRSteps
import Definitions.hex_20.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
import Definitions.hex_ae.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineIndex
import Definitions.hex_a5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLineDegree
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.SectionIndexNormAlt
variable {T : Type} {K' : Type} [Field K'] {y : (Σ _ : Unit, T) → K'}
namespace GroundTheory.Heights₂.Heights.SectionIndexNormAlt
theorem _root_.solution (p : Σ _ : Unit, T) (t : T) :
    y p / y ⟨(), t⟩ ∈ chartRingZ y (fun _ => t) :=
  Algebra.subset_adjoin ⟨p, rfl⟩
end GroundTheory.Heights₂.Heights.SectionIndexNormAlt
