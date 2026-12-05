-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.rootP_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:42:09.58337+00:00
-- url     : https://prove2.me/submissions/cb095843-1d5a-4180-bf58-5f0a34e61e0a

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_3a.hex_cb.Thm_GlobalTheory_LeviCut_GridScalarProof_adj_mem_vanSub
import Theorems.hex_1c.hex_40.Thm_GlobalTheory_LeviCut_GridScalarProof_proj_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem solution {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {s : Finset ℕ} (he : GlRel N e)
    {i j : ℕ} (hi : i < N) (hj : j < N) (hs : i ∈ s ↔ j ∈ s) (K : ℕ) :
    ∀ U ∈ vanSub N e lam s, rootP (fun c d => adj (e c d)) K i j U ∈ vanSub N e lam s := by
  exact proj_mem (fun U hU => adj_mem_vanSub he hi hj hs hU) (fun U hU => adj_mem_vanSub he hj hi hs.symm hU) _ _
