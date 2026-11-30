-- Prove2me | solution 1 for GlobalTheory.psco_t_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:21:24.981129+00:00
-- url     : https://prove2.me/submissions/7712ea82-3567-44f6-abd8-a1bfd365e040

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedDetDivergenceMemIdeal
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PscoTCore
import Theorems.hex_dc.hex_08.Thm_GlobalTheory_weighted_det_divergence_mem_ideal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.PsCo.Cw2a.CoreCondition := by
  intro A _ _ I _ _ D dm J Z u η E μ r h1 h2 h3 h4 h5
  exact GlobalTheory.weighted_det_divergence_mem_ideal (K := ℂ) D dm J Z u η E μ r h1 h2 h3 h4 h5
end GlobalTheory
