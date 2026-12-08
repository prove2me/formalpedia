-- Prove2me | solution 3 for Formalism.L2.G.Model.TS.lastIdx_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:41.621924+00:00
-- url     : https://prove2.me/submissions/542d5edc-0666-4415-9793-0c8503a7b8d4

import Definitions.hex_6c.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormSK
import Definitions.hex_fb.hex_75.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FormSK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.INST
theorem solution (m : ℕ) : lastIdx (m + 1) = Fin.last m := by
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
  | (try unfold lastIdx; try unfold Fin.last; first | rfl | omega | ring | norm_num | simp_all | grind)
