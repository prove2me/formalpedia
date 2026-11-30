-- Prove2me | solution 1 for P2M_Formalism_L2_etaN_eq_etaJ__0e49e235f551
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:01:01.024542+00:00
-- url     : https://prove2.me/submissions/e1770d7d-d825-4c78-8cfd-4cdb4fb86ef1

import Definitions.hex_6d.hex_ed.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
import Definitions.hex_91.hex_1e.Def_ReciprocityTheory_ReductiveGroups_LocalHeights_Imports
import Definitions.hex_75.hex_26.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_EtaClosed
import Theorems.hex_3f.hex_92.Thm_Formalism_L2_etaN_eq_etaJ_of_muAt_ne
import Theorems.hex_69.hex_4a.Thm_ReciprocityTheory_ChartRestriction_L3H_heckeStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (HT : HeckeTied D M) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w :=
  etaN_eq_etaJ_of_muAt_ne T ReciprocityTheory.ChartRestriction.L3H.heckeStd HT h1 h2 hw
end Formalism.L2
