-- Prove2me | solution 1 for GlobalTheory.LTTilt.isTiltOf_actT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:16.747219+00:00
-- url     : https://prove2.me/submissions/8b1e40f0-e87e-46c8-a6a4-510ad44fe5bd

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm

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
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (g : GQ l) (f : ℕ) (π : OC l) {x : OCb l}
    {v w : ℕ → OC l} (hx : IsTiltOf f π x v) (hw : ∀ n, (w n : ℂ_[l]) = AI.actC g (v n)) :
    IsTiltOf f π (AI.actT g x) w := by
  intro n
  obtain ⟨y, hy, hyv⟩ := hx n
  obtain ⟨y', hy', hc⟩ := AI.actT_coeff g x (f * n) y hy
  refine ⟨y', hc, (mem_span_iff_norm _ _).2 ?_⟩
  have h := (mem_span_iff_norm _ _).1 hyv
  push_cast at h ⊢
  rw [hy', hw, ← map_sub, AI.actC_norm]
  exact h
end GlobalTheory.LTTilt
