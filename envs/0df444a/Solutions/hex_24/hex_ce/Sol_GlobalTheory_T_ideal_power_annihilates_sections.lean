-- Prove2me | solution 1 for GlobalTheory.T.ideal_power_annihilates_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:14:12.064524+00:00
-- url     : https://prove2.me/submissions/a3f320b3-f071-4957-8bf3-cbf1bd49b205

import Mathlib
import Definitions.hex_07.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerAnnihilatesSections
import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_18.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerAnnihilatesSectionsStatement
import Theorems.hex_f3.hex_30.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_pow_smul_top_secOnR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (e : ℕ) (M : LB (Y e).left) (V : (Y e).left.Opens), I ^ (e + 1) • (⊤ : Submodule R (SecOnR (toR I Y e) M V)) = ⊥ := by
  first | exact @GlobalTheory.CompanionTheory.FormalAlg.Lift.pow_smul_top_secOnR | exact GlobalTheory.CompanionTheory.FormalAlg.Lift.pow_smul_top_secOnR | (intros; apply GlobalTheory.CompanionTheory.FormalAlg.Lift.pow_smul_top_secOnR <;> assumption)
end _root_.GlobalTheory.T
