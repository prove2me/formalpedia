-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.Br.subP_eq_blkRow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:50.214003+00:00
-- url     : https://prove2.me/submissions/be149746-dcaf-4f1d-b98b-92f804711617

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem solution (o : ι → Matrix (Fin n) (Fin n) ℂ) : subP o = blkRow o := by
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
  | (try unfold subP; try unfold blkRow; first | rfl | omega | ring | norm_num | simp_all | grind)
