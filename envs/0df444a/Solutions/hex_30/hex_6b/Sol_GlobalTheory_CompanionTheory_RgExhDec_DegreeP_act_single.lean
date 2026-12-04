-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhDec.DegreeP.act_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:20:31.719136+00:00
-- url     : https://prove2.me/submissions/f616db50-1460-409c-81c4-cd249fa4f305

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
import Theorems.hex_80.hex_b7.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_actL_apply
import Theorems.hex_83.hex_6e.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_actL_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.CompanionTheory.RgExhDec.DegreeP
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) :
    actM E (Matrix.single a b 1) = E a b := by
  rw [← actL_apply, actL_single, one_smul]
end GlobalTheory.CompanionTheory.RgExhDec.DegreeP
