-- Prove2me | solution 1 for GlobalTheory.TateTop.eval_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:36:42.736925+00:00
-- url     : https://prove2.me/submissions/e3713688-87a7-47c7-aa19-e05b078bf1ae

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_0e.hex_c5.Thm_GlobalTheory_TateTop_finite_dual
import Theorems.hex_0d.hex_62.Thm_GlobalTheory_TateTop_card_dual_le
import Theorems.hex_8d.hex_b5.Thm_GlobalTheory_TateTop_exists_dual_ne_zero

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
variable {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M] [Module (ZMod n) M] [Finite M]
namespace GlobalTheory.TateTop
theorem _root_.solution : Function.Bijective (Module.Dual.eval (ZMod n) M) := by
  have := finite_dual (n := n) (M := M)
  have := finite_dual (n := n) (M := Module.Dual (ZMod n) M)
  have hinj : Function.Injective (Module.Dual.eval (ZMod n) M) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (n := n) h
    exact hφ (DFunLike.congr_fun hx φ)
  exact hinj.bijective_of_nat_card_le (card_dual_le.trans card_dual_le)
end GlobalTheory.TateTop
