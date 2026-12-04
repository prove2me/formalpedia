-- Prove2me | solution 1 for GlobalTheory.T.norm_one_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:28.494837+00:00
-- url     : https://prove2.me/submissions/9b822709-4f43-4189-acb4-6d10f0cddbc1

import Mathlib
import Definitions.hex_cc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOne
import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Theorems.hex_98.hex_5a.Thm_GlobalTheory_Mem_Col2_IdxEx_det_eq_one_of_mem_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (n c : ℕ), ∀ r ∈ Loc.N1 F n c, LinearEquiv.det r = 1 := by
  first | exact @GlobalTheory.Mem.Col2.IdxEx.det_eq_one_of_mem_unip | exact GlobalTheory.Mem.Col2.IdxEx.det_eq_one_of_mem_unip | (intros; apply GlobalTheory.Mem.Col2.IdxEx.det_eq_one_of_mem_unip <;> assumption)
end _root_.GlobalTheory.T
