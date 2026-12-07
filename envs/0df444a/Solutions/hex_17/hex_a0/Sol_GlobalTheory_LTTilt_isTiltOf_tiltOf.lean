-- Prove2me | solution 1 for GlobalTheory.LTTilt.isTiltOf_tiltOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:43.977213+00:00
-- url     : https://prove2.me/submissions/8cb718c3-ada5-420e-a0b7-32571f9765e8

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_fa.hex_f7.Thm_GlobalTheory_LTTilt_compat_pow
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))]
variable (f : ℕ) (π : O)
variable {f π}
namespace GlobalTheory.LTTilt
theorem _root_.solution (hf : 0 < f) (hπl : (l : O) ∈ span {π}) (N : ℕ) (hN : π ^ N ∈ span {(l : O)})
    (v : ℕ → O) (hv : ∀ n, v (n + 1) ^ (l ^ f) - v n ∈ span {π}) :
    IsTiltOf f π (tiltOf hf hπl N hN v hv) v := by
  intro n
  refine ⟨v (f * n + N) ^ (l ^ (f * (f * n + N) - f * n)), rfl, ?_⟩
  have hn : n ≤ f * n := Nat.le_mul_of_pos_left _ hf
  obtain ⟨t, ht⟩ : ∃ t, f * n + N = n + t := ⟨f * n + N - n, by omega⟩
  have e1 : f * (f * n + N) - f * n = f * t := by
    have : f * (f * n + N) = f * n + f * t := by rw [ht, mul_add]
    omega
  rw [e1, ht, pow_mul]
  exact compat_pow _ _ hv t n
end GlobalTheory.LTTilt
