-- Prove2me | solution 1 for GlobalTheory.GLq.DetRoot.isChar_hcL_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:30:50.187921+00:00
-- url     : https://prove2.me/submissions/e87add8a-8d39-4635-98c4-e9a2375412d6

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_7f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituent
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCuspidalListHarishChandraPairingNeZero
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_35.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterLabelRootOfHarishChandraConstituent
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_GLq_IpCuspProd_isChar_of_isCusp
import Theorems.hex_63.hex_5d.Thm_GlobalTheory_T_harishChandraProductList_isCharacter_and_perm_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.DetRoot
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLq.DetRoot
theorem _root_.solution (K : List (Pc g)) (hK : ∀ p ∈ K, IsCusp p.2) (m : ℕ) (hm : degL K = m) :
    IsChar (hcL K m) :=
  (GlobalTheory.T.harishChandraProductList_isCharacter_and_perm_invariant g K K m hm.symm (fun p hp => GlobalTheory.GLq.IpCuspProd.isChar_of_isCusp (hK p hp))).1
end GlobalTheory.GLq.DetRoot
