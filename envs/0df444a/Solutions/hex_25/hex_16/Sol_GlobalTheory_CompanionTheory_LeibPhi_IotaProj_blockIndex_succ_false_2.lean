-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LeibPhi.IotaProj.blockIndex_succ_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:44.972587+00:00
-- url     : https://prove2.me/submissions/6abe413c-dfaf-42c4-93ef-39f10a60096f

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_55.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.LeibPhi.IotaProj
theorem solution (m j : ℕ) (a : Fin m) :
    eGP m (j + 1) ⟨false, a⟩ = (Fin.castSucc (eGP m j ⟨false, a⟩) : Fin (m + j + 1 + 1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
