-- Prove2me | solution 1 for GlobalTheory.T.koecher_principle_flagDomain_frequencies_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:57.760244+00:00
-- url     : https://prove2.me/submissions/c539b32b-2a38-463a-b50e-bd9e45230c84

import Mathlib
import Definitions.hex_0e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonneg
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_b9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonnegStatement
import Theorems.hex_ba.hex_d0.Thm_GlobalTheory_freqNonneg_of_thickBdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : OrbitThickSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ), 1 < Module.finrank ℚ E / 2 → X.IsSec la P → ThickBdd X (X.pnorm la P) → FreqNonneg X la P := by
  first | exact @GlobalTheory.freqNonneg_of_thickBdd | exact GlobalTheory.freqNonneg_of_thickBdd | (intros; apply GlobalTheory.freqNonneg_of_thickBdd <;> assumption)
end _root_.GlobalTheory.T
