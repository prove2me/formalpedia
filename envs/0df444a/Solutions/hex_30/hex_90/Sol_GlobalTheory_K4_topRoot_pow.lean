-- Prove2me | solution 1 for GlobalTheory.K4.topRoot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:29.45345+00:00
-- url     : https://prove2.me/submissions/b0d0df97-70e2-4f29-a093-2e0fd8d57694

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_57.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Mdl
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.NeedB GlobalTheory.KEdge
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
attribute [local instance] algMdl
namespace GlobalTheory.K4
theorem _root_.solution (X : Tower Ω ε) (M : ℕ) {m : ℕ} (hm : m ≠ 0) {w : X.K} (hw : w ∈ topL X M) :
    topRoot X M m w ^ m = algebraMap (topL X M) (topBar X M) ⟨w, hw⟩ := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (topL X M) (topBar X M) ⟨w, hw⟩) (Nat.pos_of_ne_zero hm)
  obtain ⟨f, hf, h⟩ := Classical.epsilon_spec (p := fun a : topBar X M =>
    ∃ f : topL X M, (f : X.K) = w ∧ a ^ m = algebraMap (topL X M) (topBar X M) f) ⟨a, ⟨w, hw⟩, rfl, ha⟩
  subst hf
  exact h
end GlobalTheory.K4
