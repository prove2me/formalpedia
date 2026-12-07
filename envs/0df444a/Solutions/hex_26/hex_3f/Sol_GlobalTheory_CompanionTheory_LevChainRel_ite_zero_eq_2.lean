-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LevChainRel.ite_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:29.230055+00:00
-- url     : https://prove2.me/submissions/f1589db6-26fc-4561-95db-02d55de268b5

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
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
theorem solution (P : Prop) [Decidable P] (X : ℂ) : (if P then X else 0) = (if P then 1 else 0) * X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
