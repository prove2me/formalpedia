-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.tau_degree_on_path_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:11.845305+00:00
-- url     : https://prove2.me/submissions/fbec276f-d077-47a9-8cb9-4b24f78ba167

import Definitions.hex_a1.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TauDegreeOnPathBound
import Definitions.hex_e2.hex_25.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_LDigits
import Definitions.hex_2a.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DminusLeBeS
import Theorems.hex_69.hex_40.Thm_Formalism_MainNotions_SelectionLemmas_Pf_tele_le
import Theorems.hex_41.hex_22.Thm_Formalism_MainNotions_SelectionLemmas_Pf_dminus_le_beS
import Theorems.hex_0e.hex_58.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_vec
import Theorems.hex_ab.hex_57.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_neg_dminus_le_mu
import Theorems.hex_a9.hex_f5.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_step_vec
import Theorems.hex_00.hex_b1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_k_r_le_segN
import Theorems.hex_14.hex_b9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segE_eq_fr_iff
import Theorems.hex_c5.hex_2d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_segE_lt_fr_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : TauDegreeOnPathBound := by
  intro p n' r K _ _ _ X hX j b μ dd hP i hi
  classical
  have hr : 0 < r := NeZero.pos r
  have hV := hX.valid
  have hrN := k_r_le_segN X.F hV hr j
  obtain ⟨P, hPμ⟩ := hP.path
  have hil := i.isLt
  have hnot : ¬ i.val < segN X.F j - r := fun h => by
    have := (segE_lt_fr_iff X.F hV hr j i).mpr h
    omega
  have ht : i.val - (segN X.F j - r) < r := by omega
  have hseg : segE X.F j i = X.F.fr j (i.val - (segN X.F j - r)) :=
    (segE_eq_fr_iff X.F hV j i ht).mpr (by omega)
  have hvec : (segLL X.F j).vec i = true := by
    rw [comb_vec, hseg]; exact (hV.2.2.2.2.1 j _ ht).2
  have hs := T.step_vec P i hvec
  rw [hPμ] at hs
  have hn : 0 < r + K := by omega
  have h1 := tele_le (r + K) hn (μ i.succ) (μ i.castSucc) hs.2.1
  rw [hs.2.2] at h1
  have h2 : μ i.succ ⟨0, hn⟩ = (X.beS p K j b : ℤ) :=
    hP.head i ⟨i.val - (segN X.F j - r), ht⟩ hseg ⟨0, hn⟩ (Nat.zero_le _)
  have h3 := T.neg_dminus_le_mu P i.val (by omega) ⟨r + K - 1, by omega⟩
  rw [hPμ] at h3
  have h4 := dminus_le_beS X p K hX j b μ dd hP i.val
  have h5 : μ i.castSucc = μ ⟨i.val, by omega⟩ := rfl
  rw [h2, h5] at h1
  have h4' : (T.dminus (segLL X.F j) dd i.val : ℤ) ≤ (X.beS p K j b : ℤ) := by exact_mod_cast h4
  have : (dd i : ℤ) ≤ 2 * (X.beS p K j b : ℤ) := by linarith
  exact_mod_cast this
end Formalism.MainNotions.SelectionLemmas.Pf
