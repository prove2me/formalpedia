-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.resB_aL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:28.425262+00:00
-- url     : https://prove2.me/submissions/5c311b2b-48fb-448c-9c02-58de90d709a0

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_CompanionTheory_ConeCech_aL_succ
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_CompanionTheory_ConeCech_resB_cup
import Theorems.hex_d4.hex_8c.Thm_GlobalTheory_CompanionTheory_ConeCech_resB_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
variable {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R) {U V : ObjectProperty C}
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution (h : V ≤ U) {p : ℕ} (β : Fin (p + 1) → Co (U.ι ⋙ A) 1) :
    resB A h (aL (U.ι ⋙ A) β) = aL (V.ι ⋙ A) fun i => resB A h (β i) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [aL_succ, resB_cup, ih, resB_sub, aL_succ]
end GlobalTheory.CompanionTheory.ConeCech
