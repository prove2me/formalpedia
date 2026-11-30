-- Prove2me | solution 1 for GlobalTheory.TateTop.smul_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:56:04.629216+00:00
-- url     : https://prove2.me/submissions/ce1c7518-bf2f-4b6e-a45c-d0fde486826e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_f6.hex_07.Thm_GlobalTheory_TateTop_dvd_iff_toZModPow
import Theorems.hex_20.hex_80.Thm_GlobalTheory_TateTop_smul_congr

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
theorem _root_.solution (hM : ∀ m : M, (l : ℤ_[l]) ^ r • m = 0) (a : ℤ_[l]) (m : M) :
    a • m = (PadicInt.toZModPow r a).val • m := by
  have : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[l]]
  apply smul_congr hM
  rw [dvd_iff_toZModPow, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
end GlobalTheory.TateTop
