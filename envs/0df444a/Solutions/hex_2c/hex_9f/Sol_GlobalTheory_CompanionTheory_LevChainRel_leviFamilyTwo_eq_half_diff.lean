-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:00:36.215147+00:00
-- url     : https://prove2.me/submissions/e40a71fe-7abb-4a94-bdf2-45c71854fe6f

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_fa.hex_7f.Thm_GlobalTheory_CompanionTheory_LevChainRel_evLc_letter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LevChainRel
theorem _root_.solution {lev : Fin n → ℕ} (E1 E2 : Fin n → Fin n → Module.End ℂ V) {p q : Fin n} (h : lev p = lev q) :
    secondLeviFamily lev E1 E2 p q = (1 / 2 : ℂ) • (Tc lev E1 E2 false p q - Tc lev E1 E2 true p q) := by
  unfold PositivityTheory.RgBcC.RealD.secondLeviFamily
  rw [GlobalTheory.CompanionTheory.LevChainRel.evLc_letter E1 E2 false h,
    GlobalTheory.CompanionTheory.LevChainRel.evLc_letter E1 E2 true h]
end GlobalTheory.CompanionTheory.LevChainRel
