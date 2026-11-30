-- Prove2me | solution 1 for Formalism.BasicNotions.D7.intW_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:39.115724+00:00
-- url     : https://prove2.me/submissions/fdc2e5dd-7d04-4ee3-83fa-658250f48e45

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_a3.hex_9a.Thm_Formalism_BasicNotions_D7_intW_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.D7
open IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution (w : D.what₂.places.Pl) : IsFractionRing (intW D.what₂.places w) D.what₂.LL := by
  rw [D.intW_eq w]
  exact inferInstanceAs (IsFractionRing ((D.plEq w).valuation D.what₂.LL).valuationSubring D.what₂.LL)
end Formalism.BasicNotions.D7
