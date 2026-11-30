-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.resB_fP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:02:03.379958+00:00
-- url     : https://prove2.me/submissions/f99471c4-e379-4fe4-8f9f-162100dbd24c

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_CompanionTheory_ConeCech_resB_cup
import Theorems.hex_a5.hex_66.Thm_GlobalTheory_CompanionTheory_ConeCech_resB_pow
import Theorems.hex_17.hex_fe.Thm_GlobalTheory_CompanionTheory_ConeCech_resB_aL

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
theorem _root_.solution (h : V ≤ U) (z : Co (U.ι ⋙ A) 2) {p : ℕ} (β : Fin (p + 1) → Co (U.ι ⋙ A) 1) (k q : ℕ)
    (e : 2 * k + (p + 1) = q) :
    resB A h (fP (U.ι ⋙ A) z β k q e) = fP (V.ι ⋙ A) (resB A h z) (fun i => resB A h (β i)) k q e := by
  unfold fP
  rw [resB_cup, resB_cup, resB_pow, resB_aL]
end GlobalTheory.CompanionTheory.ConeCech
