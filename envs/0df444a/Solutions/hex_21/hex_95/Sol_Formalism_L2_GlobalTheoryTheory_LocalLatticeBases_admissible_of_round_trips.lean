-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.admissible_of_round_trips
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:15.369421+00:00
-- url     : https://prove2.me/submissions/a84ec0f7-a22e-4167-8921-40d34d281ccc

import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Theorems.hex_9a.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_elements_exist_all
import Theorems.hex_91.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_admissible_of_diamonds_and_round_trips


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (hR : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → Formalism.MainNotions.product_first_zeroth_parts.RoundUp D u ∧ Formalism.MainNotions.product_first_zeroth_parts.RoundDn D u) :
    LinkAdmT := by
  exact admissible_of_diamonds_and_round_trips (fun _ _ Tf _ => diamond_elements_exist_all Tf) hR
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
