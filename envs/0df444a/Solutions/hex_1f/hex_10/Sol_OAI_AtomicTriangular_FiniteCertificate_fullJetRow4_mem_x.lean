-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.fullJetRow4_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T03:58:44.890204+00:00
-- url     : https://prove2.me/submissions/6e23a5b8-c72f-4a03-98b3-758fe456db28

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_9d.hex_22.Def_OAIQ257X008
import Theorems.hex_fe.hex_cb.Thm_OAI_AtomicTriangular_FiniteCertificate_columnTable_mem_x
import Theorems.hex_c7.hex_d4.Thm_OAI_AtomicTriangular_FiniteCertificate_jetTable_mem_x

section
-- module Solutions.OAIQ250_TR.Triangular_Certificate_JetMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma fullJetBox_mem (i : Fin 20) (col : Fin 23) : (fullJetBox i col).Mem (fullJetMatrix i col) := by
  have hh := (CI.mem_sum (fun j => CI.mem_mul (jetTable_mem_x (if col.val=22 then 0 else 1) i j)
    (columnTable_mem_x col j))).1
  by_cases hc : col.val=22
  · simpa [fullJetBox, fullJetMatrix, jet, damping, hc] using hh
  · simpa [fullJetBox, fullJetMatrix, jet, damping, hc] using hh

lemma fullJetRow4_calc (col : Fin 23) : fullJetBox 4 col = fullJetRow4 col := by
  revert col
  decide +kernel
lemma fullJetRow4_mem_x_oai (col : Fin 23) : (fullJetRow4 col).Mem (fullJetMatrix 4 col) := by
  rw [← fullJetRow4_calc]
  exact fullJetBox_mem 4 col
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.fullJetRow4_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.fullJetRow4_mem_x_oai
