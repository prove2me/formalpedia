-- Prove2me | solution 1 for Formalism.REAL.generatorPowUpperVanish_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:24:02.021705+00:00
-- url     : https://prove2.me/submissions/50671cdc-e18c-461b-bd1e-3dc35437652e

import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_d5.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorPowUpperVanishHolds
import Theorems.hex_f1.hex_6f.Thm_Formalism_REAL_generatorPowCovariance_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.REAL
namespace Formalism.REAL
theorem _root_.solution : UpperKill := by
  intro V _ _ n E ν v hE hv k
  obtain ⟨hd, hu⟩ := hv
  induction k with
  | zero => intro a b hab; simp [epow, ne_of_lt hab]
  | succ k ih =>
    intro a b hab
    simp only [epow, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro c _
    rw [Module.End.mul_apply]
    rcases lt_trichotomy c b with hcb | hcb | hcb
    · rw [hu c b hcb, map_zero]
    · subst hcb
      rw [hd c, map_smul, ih a c hab, smul_zero]
    · have hcov := generatorPowCovariance_holds (Module.End ℂ V) n E hE k a c c b
      rw [if_neg (ne_of_gt hab), if_pos rfl, zero_sub] at hcov
      have h2 : epow E k a c * E c b = E c b * epow E k a c + epow E k a b := by
        rw [← neg_neg (epow E k a b), ← hcov]
        abel
      have h3 : (epow E k a c) (E c b v) = (epow E k a c * E c b) v := rfl
      rw [h3, h2, LinearMap.add_apply, Module.End.mul_apply, ih a c (hab.trans hcb), map_zero, ih a b hab,
        zero_add]
end Formalism.REAL
