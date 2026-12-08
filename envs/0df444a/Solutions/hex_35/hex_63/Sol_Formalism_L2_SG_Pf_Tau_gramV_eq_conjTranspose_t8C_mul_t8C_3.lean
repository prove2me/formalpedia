-- Prove2me | solution 3 for Formalism.L2.SG.Pf.Tau.gramV_eq_conjTranspose_t8C_mul_t8C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:04:03.885523+00:00
-- url     : https://prove2.me/submissions/766b19d9-4c58-4a79-b576-96fa3a3ccb81

import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Definitions.hex_b3.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_T8m
import Definitions.hex_5b.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MinkowskiSubmoduleShortVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
theorem solution (I : AutInst) (x : I.GA) (v : InfinitePlace I.F) {j : ℕ} (b : Fin j → Fin I.n → I.E) :
    gramV I x v b = (t8C I x v b)ᴴ * t8C I x v b := by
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
  | (try unfold gramV; try unfold t8C; first | rfl | omega | ring | norm_num | simp_all | grind)
