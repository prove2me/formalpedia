-- Prove2me | solution 1 for GlobalTheory.SplitFlag.mem_wPart_comp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:35:34.892725+00:00
-- url     : https://prove2.me/submissions/0701503c-563c-432e-a32a-680ac96abf74

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRank
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Theorems.hex_62.hex_5f.Thm_GlobalTheory_SplitFlag_perp_perp
import Theorems.hex_b4.hex_29.Thm_GlobalTheory_SplitFlag_splitIncl_mem_extSub_iff
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d5.hex_0b.Thm_GlobalTheory_AdelicU_split_ext
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}
variable (hc : CMData F E) (h : IsCMExt F E hc.sig) (hJ : IsHermND hc.sig V.gram) (τ : E →ₐ[F] Fv F v)
include h hJ
namespace GlobalTheory.SplitFlag
theorem _root_.solution {W : Submodule E V.V} {u' : Fin V.rank → Fv F v} :
    u' ∈ wPart (τ.comp hc.sig) W ↔ ∀ u ∈ wPart τ (perp V W), u' ⬝ᵥ V.gram.map τ *ᵥ u = 0 := by
  rw [← splitIncl_mem_extSub_iff hc h (τ.comp hc.sig)]
  conv_lhs => rw [← perp_perp W]
  rw [GlobalTheory.Cusp.mem_extSub_perp hc V]
  constructor
  · rintro H _ ⟨x, hx, rfl⟩
    have := congrArg (splitProj (τ.comp hc.sig)) (H x hx)
    change splitProj (τ.comp hc.sig) (hLin hc.sig V.gram (Fv F v) (splitIncl h (τ.comp hc.sig) u') x) = _ at this
    rwa [splitProj_comp_hLin h hJ, splitVec_splitIncl, map_zero] at this
  · intro H x hx
    change hLin hc.sig V.gram (Fv F v) (splitIncl h (τ.comp hc.sig) u') x = 0
    refine split_ext h τ ?_ ?_
    · rw [splitProj_hLin, splitVec_splitIncl_comp, map_zero, Matrix.mulVec_zero, dotProduct_zero]
    · rw [splitProj_comp_hLin h hJ, splitVec_splitIncl, map_zero]
      exact H _ ⟨x, hx, rfl⟩
end GlobalTheory.SplitFlag
