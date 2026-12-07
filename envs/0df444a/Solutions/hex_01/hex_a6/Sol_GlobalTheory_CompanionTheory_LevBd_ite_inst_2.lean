-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LevBd.ite_inst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:05.29767+00:00
-- url     : https://prove2.me/submissions/67f2787a-37fd-46b1-948f-1d2edcadf730

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution {M : Type*} {P : Prop} (i j : Decidable P) (x y : M) : @ite _ P i x y = @ite _ P j x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
