-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SemiClass.creL_annL_top_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:24.650486+00:00
-- url     : https://prove2.me/submissions/f8f09638-efcb-4457-afe7-fab7ba2da2b4

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
import Definitions.hex_3a.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemisimpleClassificationReal
import Theorems.hex_ad.hex_64.Thm_GlobalTheory_CompanionTheory_SemiClass_creL_annL
import Theorems.hex_af.hex_25.Thm_GlobalTheory_CompanionTheory_SemiClass_top_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemiClass
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.SemiClass
theorem _root_.solution {lev : Fin n → ℕ} {l : Lt n} (x : V) (h : l ∈ omU lev) :
    creL l (annL l (Pi.single (omU lev) x : Cq n V)) = Pi.single (omU lev) x := by
  ext B
  rw [creL_annL]
  split_ifs with hB
  · rfl
  · rw [top_app, if_neg (fun e => hB (by rw [e]; exact h))]
end GlobalTheory.CompanionTheory.SemiClass
