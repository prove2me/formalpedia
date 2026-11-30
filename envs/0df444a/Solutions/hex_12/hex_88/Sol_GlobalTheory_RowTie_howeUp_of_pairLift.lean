-- Prove2me | solution 1 for GlobalTheory.RowTie.howeUp_of_pairLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:28:34.704605+00:00
-- url     : https://prove2.me/submissions/4346b600-a3ee-49e4-9fcb-ddf96dc46a86

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutomorphicRepEqOfEqAtAlmostAllSplitPlacesStatement
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityUpwardOfLocalThetaSplitPlaces
import Theorems.hex_10.hex_9b.Thm_GlobalTheory_T_automorphicRep_eq_of_eq_at_almost_all_split_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie
namespace GlobalTheory.RowTie
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N)
    (i : N.Loc), GlobalTheory.RowTie.PairLift N A i → GlobalTheory.RowTie.BCEx N A i → GlobalTheory.RowTie.SplitBC N A i →
    GlobalTheory.RowTie.RepOfLoc N A i → GlobalTheory.ThetaExh.HoweUp N A i := by
  intro R H what₂ N A i hL hB hS hR σ P P' hP hP'
  refine GlobalTheory.T.automorphicRep_eq_of_eq_at_almost_all_split_places R H what₂ N A i hB hS hR P P' (Filter.Eventually.of_forall fun w hw => ?_)
  rw [hL σ P hP w hw, hL σ P' hP' w hw]
end GlobalTheory.RowTie
