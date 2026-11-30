-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SignChain.sdot_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:00:10.808727+00:00
-- url     : https://prove2.me/submissions/6e6a6e6e-8bd7-4311-8c43-dd71289e6cc4

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.SignChain
theorem _root_.solution (e : Fin m → SignType) (a : Fin m → ℝ) (i : Fin m) (w : SignType) :
    sdot (Function.update e i w) a = sdot e a + ((w : ℝ) * a i - (e i : ℝ) * a i) := by
  unfold sdot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ (fun j => (e j : ℝ) * a j) (Finset.mem_univ i)]
  have : ∑ x ∈ Finset.univ.erase i, ((Function.update e i w x : SignType) : ℝ) * a x =
      ∑ x ∈ Finset.univ.erase i, (e x : ℝ) * a x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring
end GlobalTheory.CompanionTheory.SignChain
