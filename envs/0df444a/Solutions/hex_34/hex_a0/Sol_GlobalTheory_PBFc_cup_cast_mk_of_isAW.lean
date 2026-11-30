-- Prove2me | solution 1 for GlobalTheory.PBFc.cup_cast_mk_of_isAW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:17:29.580128+00:00
-- url     : https://prove2.me/submissions/d10b7741-130b-44ab-8af8-c9fe48073896

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_11.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductCastMkOfIsAlexanderWhitney
import Theorems.hex_9d.hex_d8.Thm_GlobalTheory_PBFc_cup_cast_mk_of_isAW_rec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
open GlobalTheory GlobalTheory.PBFc
namespace GlobalTheory.PBFc
theorem _root_.solution : ∀ (q : ℕ) {S : Spc} (i : ℤ) (j : ℕ) (m : ℤ) (α : Cocycle ((chains (ZMod q)).obj S) (res _ (tw q (i - (j : ℤ)))) (m - 2 * (j : ℤ))) (β : Cocycle ((chains (ZMod q)).obj S) (res _ (tw q (j : ℤ))) (2 * (j : ℤ))) (γ : Cocycle ((chains (ZMod q)).obj S) (res _ (tw q i)) m), (twPairI q i (j : ℤ)).IsAW (sub_add_cancel m _) α.1 β.1 γ.1 → ((cup q (CohomologyClass.mk α) (CohomologyClass.mk β)).cast (by ring) (by ring) : Ht q S m i) = CohomologyClass.mk γ := by
  intro q S i j m α β γ h
  exact cup_cast_mk_of_isAW_rec q (i - (j : ℤ)) (j : ℤ) i (m - 2 * (j : ℤ)) (2 * (j : ℤ)) m
    (sub_add_cancel i _) (sub_add_cancel m _) α β γ h
end GlobalTheory.PBFc
