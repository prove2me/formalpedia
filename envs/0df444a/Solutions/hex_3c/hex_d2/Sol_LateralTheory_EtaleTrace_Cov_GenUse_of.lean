-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenUse_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:48.272252+00:00
-- url     : https://prove2.me/submissions/3403d0b7-3e9b-43dd-a5ee-9148610e1c22

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_c8.hex_0d.Def_Development_EtaleCohomology_EtaleTrace_GenUsePf
import Theorems.hex_85.hex_bb.Thm_LateralTheory_EtaleTrace_Cov_genUse_ne
import Theorems.hex_02.hex_18.Thm_LateralTheory_EtaleTrace_Cov_genUseLoc
import Theorems.hex_1b.hex_0e.Thm_LateralTheory_EtaleTrace_Cov_genUseNZ
import Theorems.hex_3a.hex_71.Thm_LateralTheory_EtaleTrace_Cov_genUseRangeOf_of
import Theorems.hex_b2.hex_cc.Thm_LateralTheory_EtaleTrace_Cov_genUseRangeTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (hB : GenUseBack) : GenUse := by
  have hT := genUseRangeTo
  have hL := genUseLoc
  have hO := genUseRangeOf_of genUseNZ
  intro k _ X _ p N ι v hG
  refine ⟨fun n hn f hf x => ⟨fun hx => ⟨genUse_ne p ι v hG n hn f hf x hx, hL k p N ι v hG n hn f hf x hx⟩,
    fun h => hB k p N ι v hG n hn f hf x h.1 h.2⟩, fun z => ⟨hT k p N ι v hG z, ?_⟩⟩
  rintro ⟨n, f, g, hf, hg, hne, rfl⟩
  exact hO k p N ι v hG n f g hf hg hne
end LateralTheory.EtaleTrace.Cov
