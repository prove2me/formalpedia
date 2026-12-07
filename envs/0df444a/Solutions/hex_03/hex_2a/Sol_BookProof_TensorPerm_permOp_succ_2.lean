-- Prove2me | solution 2 for BookProof.TensorPerm.permOp_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:26.10234+00:00
-- url     : https://prove2.me/submissions/11e4c854-319f-4027-a446-802ace118503

-- Generated from ChapterTensorPermutation.lean — theorem BookProof.TensorPerm.permOp_succ
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Mathlib
import Definitions.hex_ba.hex_d1.Def_ChapterTensorPermutation
import Definitions.hex_99.hex_63.Def_ChapterGaugeUnconstrainedSpectrum
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.ChapterGaugeUnconstrainedSpectrum
open BookProof.TensorCore
open BookProof.TensorPerm



open scoped TensorProduct
open BookProof.TensorCore BookProof.GroupAverage

noncomputable section

variable (E : BookProof.TensorCore.IPSpace)
theorem solution (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    permOp E (n + 1) σ = (swap0 E (n + 1) (Equiv.Perm.decomposeFin σ).1).trans
      (liftTail E (permOp E n (Equiv.Perm.decomposeFin σ).2)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
