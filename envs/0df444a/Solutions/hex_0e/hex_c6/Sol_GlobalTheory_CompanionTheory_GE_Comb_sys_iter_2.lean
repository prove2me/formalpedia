-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Comb.sys_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:02.080654+00:00
-- url     : https://prove2.me/submissions/8e8bac86-fdb5-41b7-8f13-8983a80d6128

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_00.hex_70.Thm_GlobalTheory_CompanionTheory_GE_Comb_powSub_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem _root_.solution (hS : ClosedSys I E S) (e j : ℕ) : S e ≤ S (e + j) ⊔ powSub I E (e + 1) := by
  induction j with
  | zero => exact le_sup_left
  | succ j ih =>
    refine ih.trans (sup_le ((hS.succ (e + j)).le.trans (sup_le le_sup_left ?_)) le_sup_right)
    exact (powSub_anti I E (by omega)).trans le_sup_right
end GlobalTheory.CompanionTheory.GE.Comb
