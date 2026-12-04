-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.idxHyp_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:48:10.281936+00:00
-- url     : https://prove2.me/submissions/3637f38a-e344-4b86-ba50-6171e45cf4b8

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_90.hex_a6.Thm_Formalism_MainNotions_Gaps_LG_host_core
import Theorems.hex_e9.hex_05.Thm_Formalism_MainNotions_Gaps_LG_hs_card
import Theorems.hex_9c.hex_e7.Thm_Formalism_MainNotions_Gaps_LG_hs_val
import Theorems.hex_12.hex_e5.Thm_Formalism_MainNotions_Gaps_LevGap_T_split_of_levHyp
import Theorems.hex_03.hex_8c.Thm_Formalism_MainNotions_Gaps_LevGap_factTNeG
import Theorems.hex_52.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_finrank_F
import Theorems.hex_f8.hex_35.Thm_Formalism_MainNotions_Gaps_LevGap_k_pos
import Theorems.hex_72.hex_79.Thm_Formalism_MainNotions_Gaps_LevGap_split_F


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.CC.Idx
theorem _root_.solution (T : ℕ) (pz : 𝓞 H.E) (piG : Fin 2 → 𝓞 H.E) (h : LevHyp H T pz piG) :
    IdxHyp (hostPar H T pz piG) R.f := by
  have hs := Formalism.MainNotions.Gaps.LevGap.T_split_of_levHyp H T pz piG h
  exact
  { k_pos := Formalism.MainNotions.Gaps.LevGap.k_pos R
    J_one := rfl
    norm := h.pz_norm
    T_prime := h.T_prime
    g_prime := H.g_prime
    T_g := Formalism.MainNotions.Gaps.LevGap.factTNeG H T pz piG h
    g_ne := H.g_ne
    core_alt := fun v hv => host_core H T h.T_prime hs v hv
    valuation_at_places_over_T := fun v hv => hs_val H T h.T_prime hs v hv
    card_alt := fun v hv => hs_card H T h.T_prime hs v hv
    card_g := fun i v hv => hs_card H (H.g i) (H.g_prime i) (h.g_split i) v hv
    num_places_over_T := (Formalism.MainNotions.Gaps.LevGap.split_F H T h.T_prime hs).trans (Formalism.MainNotions.Gaps.LevGap.finrank_F H)
    num_g := fun i => (Formalism.MainNotions.Gaps.LevGap.split_F H (H.g i) (H.g_prime i) (h.g_split i)).trans
      (Formalism.MainNotions.Gaps.LevGap.finrank_F H) }
end Formalism.MainNotions.Gaps.CC.Idx
