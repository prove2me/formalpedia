-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.colKillP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:11:59.717637+00:00
-- url     : https://prove2.me/submissions/32b26577-956e-4d8e-8f39-07409dcb68f4

import Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
import Definitions.hex_3c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_AevalSlice
import Definitions.hex_8d.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_ColKillP
import Theorems.hex_7b.hex_1d.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_colKill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution : ColKillP := fun _ _ _ _ pr s hs u hu q f hf _ x hx hv => colKill pr s hs u hu q f hf x hx hv
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
