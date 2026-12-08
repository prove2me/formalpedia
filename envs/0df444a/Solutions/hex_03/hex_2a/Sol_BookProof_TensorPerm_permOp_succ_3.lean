-- Prove2me | solution 3 for BookProof.TensorPerm.permOp_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:12.444953+00:00
-- url     : https://prove2.me/submissions/575d5b6c-6e3a-48ca-94c7-6c1739a3c30e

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold permOp; try unfold swap0; try unfold Equiv.Perm.decomposeFin; first | rfl | omega | ring | norm_num | simp_all | grind)
