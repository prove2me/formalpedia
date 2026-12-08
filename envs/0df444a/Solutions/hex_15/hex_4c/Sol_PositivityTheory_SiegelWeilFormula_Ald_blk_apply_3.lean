-- Prove2me | solution 3 for PositivityTheory.SiegelWeilFormula.Ald.blk_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:57:49.618327+00:00
-- url     : https://prove2.me/submissions/decaf7a8-8d76-4bf8-95fc-4a2578701334

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_b6.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_BlockIndexInrLast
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {R : Type*}
theorem solution [Zero R] {N n : ℕ} (h : n + 1 = N) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (u v : Fin N ⊕ Fin N) :
    blk h M P u v = Matrix.fromBlocks M 0 0 P (eB h u) (eB h v) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold blk; try unfold Matrix.fromBlocks; first | rfl | simp_all | ring | omega | grind | aesop)
