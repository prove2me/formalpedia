-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LevBd.sum_ite_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:01:07.930096+00:00
-- url     : https://prove2.me/submissions/1b09b69a-ee8f-46de-9d03-0023a941e210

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
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
theorem solution {κ M : Type*} [AddCommMonoid M] (s : Finset κ) (P : Prop) [Decidable P] (f : κ → M) :
    (∑ i ∈ s, if P then f i else 0) = if P then ∑ i ∈ s, f i else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
