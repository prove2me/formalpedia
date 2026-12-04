-- Prove2me | solution 1 for GlobalTheory.ChiGrid.leastSplitAuxiliaryPrimeThetaChain_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:52:46.096143+00:00
-- url     : https://prove2.me/submissions/4d01e0b0-7e6a-4c19-9bd3-1fd897f1c1ab

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_ChiGrid_rPr_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
variable (D)
namespace GlobalTheory.ChiGrid
theorem _root_.solution : (q0 D).Prime ∧ q0 D % (Formalism.MainNotions.rPrAv D * LevelStarExponents.condE D) = 1 ∧ ¬ q0 D ∣ Ideal.absNorm D.host.ccK := by
  have h1 : 0 < LevelStarExponents.condE D := by
    have := D.host.qd_big
    unfold LevelStarExponents.condE
    exact mul_pos (mul_pos D.host.QS_pos (by omega)) (by omega)
  have h2 := (rPr_spec D).1.two_le
  have h3 : 1 < Formalism.MainNotions.rPrAv D * LevelStarExponents.condE D := by nlinarith
  have h4 : Ideal.absNorm D.host.ccK ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 D.host.ccK_ne_bot
  obtain ⟨p, hp, hlt, hm⟩ := Nat.exists_prime_gt_modEq_one (k := Formalism.MainNotions.rPrAv D * LevelStarExponents.condE D)
    (Ideal.absNorm D.host.ccK) (by omega)
  refine Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ p % _ = 1 ∧ ¬ p ∣ _}) ⟨p, hp, ?_, fun h => ?_⟩
  · rw [hm, Nat.mod_eq_of_lt h3]
  · have := Nat.le_of_dvd (by omega) h; omega
end GlobalTheory.ChiGrid
