-- Prove2me | solution 1 for UpperTheory.V.Win.thmBab_of_lemmaK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:17.341773+00:00
-- url     : https://prove2.me/submissions/dc8f54ea-d7ec-46ce-acaf-4f58de59f00f

import Definitions.hex_cb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_ThmBabOf
import Definitions.hex_90.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IsAlgClosureRat
import Definitions.hex_b0.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ABoundOfIsTower
import Definitions.hex_61.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_ThmBabOfLemmaK
import Theorems.hex_7f.hex_ff.Thm_UpperTheory_V_PropA_aBound_of_isTower
import Theorems.hex_85.hex_df.Thm_UpperTheory_V_Two_fixedIn
import Theorems.hex_fb.hex_12.Thm_UpperTheory_V_Two_twoIn
import Theorems.hex_f5.hex_0d.Thm_UpperTheory_V_Win_thmBab_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.GaloisCohomology
open UpperTheory UpperTheory.V UpperTheory.V.Win
namespace UpperTheory.V.Win
theorem _root_.solution (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    (hFW : Published.FerreroWashington) (hK : ∃ CK : ℝ, LemmaK CK) : ∃ K : BConst, ∀ Ct : ℝ, 1 ≤ Ct → ThmBab K Ct :=
  have hA : Two.TowerBound := fun l _ L _ _ R h => PropA.aBound_of_isTower hP hF hT l L R h
  thmBab_of hK (Two.fixedIn hFW hA) (Two.twoIn hFW hA)
end UpperTheory.V.Win
