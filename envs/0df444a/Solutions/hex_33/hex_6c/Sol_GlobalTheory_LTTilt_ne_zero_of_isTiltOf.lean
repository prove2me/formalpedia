-- Prove2me | solution 1 for GlobalTheory.LTTilt.ne_zero_of_isTiltOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:39.303592+00:00
-- url     : https://prove2.me/submissions/b5ffa0d4-7416-4227-ba8d-d3312581453b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit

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
theorem _root_.solution (hπl : (l : O) ∈ span {π}) {v : ℕ → O} {x : PreTilt O l}
    (hx : IsTiltOf f π x v) (n : ℕ) (hn : v n ∉ span {π}) : x ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, hyv⟩ := hx n
  rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hy
  have hy' : y ∈ span {π} := (span_le.2 (Set.singleton_subset_iff.2 hπl)) hy
  apply hn
  have := (span {π}).sub_mem hy' hyv
  rwa [sub_sub_cancel] at this
end GlobalTheory.LTTilt
