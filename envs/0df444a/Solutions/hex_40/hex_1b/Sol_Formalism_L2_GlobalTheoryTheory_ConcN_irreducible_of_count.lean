-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:39.107479+00:00
-- url     : https://prove2.me/submissions/95d2161b-29e8-4b76-9c15-e8a984d9431f

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_08.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_irreducible_of_share
import Theorems.hex_7a.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_share_from_count_rows
import Theorems.hex_07.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_numbers_dominant_large

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : IrreducibleOfCount := by
  intro hSF hND C0 ε hε
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (numbers_dominant_large hND C0 ε hε)
  exact ⟨x0, fun x hx K _ _ _ I C R εC W₁ W₂ hC hN =>
    irreducible_of_share K I C R x ε εC W₁ W₂ (share_from_count_rows hSF K I C R εC W₁ W₂ hC) (hx0 x hx εC W₁ W₂ hN)⟩
end Formalism.L2.GlobalTheoryTheory.ConcN
