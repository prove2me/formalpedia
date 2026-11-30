-- Prove2me | solution 1 for GlobalTheory.TateTop.smul_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:47:54.047148+00:00
-- url     : https://prove2.me/submissions/1273ac29-c21a-42fa-93c1-d969f02543b2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
namespace GlobalTheory.TateTop
theorem _root_.solution (hM : ∀ m : M, (l : ℤ_[l]) ^ r • m = 0) {a a' : ℤ_[l]}
    (h : (l : ℤ_[l]) ^ r ∣ a - a') (m : M) : a • m = a' • m := by
  obtain ⟨w, hw⟩ := h
  rw [← sub_eq_zero, ← sub_smul, hw, mul_smul, hM]
end GlobalTheory.TateTop
