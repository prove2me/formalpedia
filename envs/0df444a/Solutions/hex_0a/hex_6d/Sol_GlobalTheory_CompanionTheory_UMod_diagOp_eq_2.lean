-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.UMod.diagOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:32:51.963488+00:00
-- url     : https://prove2.me/submissions/93b70b53-d25d-4839-a97c-7491127f7956

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod
theorem solution {ι : Type} {d : ℕ} (blk : Fin d → ι) (c : ι → ℂ) :
    diagOp blk c = op (Matrix.diagonal fun j => c (blk j)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
