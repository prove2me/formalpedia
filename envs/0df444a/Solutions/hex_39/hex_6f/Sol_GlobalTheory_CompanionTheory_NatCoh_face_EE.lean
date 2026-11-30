-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.face_EE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:27:32.281486+00:00
-- url     : https://prove2.me/submissions/512802ca-47aa-4ba5-8000-ab2f676eda65

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_a2.hex_d8.Thm_GlobalTheory_CompanionTheory_NatCoh_ch_congr
import Theorems.hex_78.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_exists_ch
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_CompanionTheory_NatCoh_face_ch
import Theorems.hex_fa.hex_15.Thm_GlobalTheory_CompanionTheory_NatCoh_E_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {p : ℕ} (a b : ℕ) (m : Ch p) :
    face (Fin.last (p + 1)).castSucc (E b (E a m)) = E (a + b) m := by
  obtain ⟨c, hc, rfl⟩ := exists_ch m
  rw [E_ch, E_ch, face_ch, E_ch]
  refine ch_congr _ _ (funext fun x => ?_)
  induction x using Fin.lastCases with
  | last =>
    have : (Fin.last (p + 1)).castSucc.succAbove (Fin.last (p + 1)) = Fin.last (p + 2) := by
      ext; simp [Fin.succAbove, Fin.lt_def]
    simp [this, add_assoc]
  | cast x =>
    have : (Fin.last (p + 1)).castSucc.succAbove x.castSucc = x.castSucc.castSucc := by
      have := x.2
      ext; simp [Fin.succAbove, Fin.lt_def]
      rw [if_pos (by omega)]; simp
    simp [this]
end GlobalTheory.CompanionTheory.NatCoh
