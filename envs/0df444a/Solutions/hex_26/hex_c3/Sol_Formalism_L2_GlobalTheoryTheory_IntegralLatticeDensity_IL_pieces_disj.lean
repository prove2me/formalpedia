-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.pieces_disj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:40:54.639061+00:00
-- url     : https://prove2.me/submissions/78e9de65-cf24-4344-9211-d1e92fb8fe45

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_73.hex_ee.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_out_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution {M La : AddSubgroup (VC D N N')} {s : Set (VC D N N')}
    (hs : IsAddFundamentalDomain La s volume) :
    Pairwise (AEDisjoint volume on fun q : La ⧸ M.addSubgroupOf La => (Quotient.out q : La) +ᵥ s) := by
  intro q q' hqq
  exact hs.aedisjoint fun h => hqq (out_inj M La h)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
