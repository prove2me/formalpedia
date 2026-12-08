-- Prove2me | solution 3 for PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG.val_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:10.348638+00:00
-- url     : https://prove2.me/submissions/aaf565af-089f-440b-bcf0-ed949996de37

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Definitions.hex_66.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_ModBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.ModW
open PI
variable {m : ℕ}
variable {G : Set (Matrix (Fin m) (Fin m) ℂ)} {hG : IsMatGroup G}
open PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG
theorem solution (x y : MG G hG) : (x * y).val = lmulQ x.toM y.val := by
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
  | (try unfold val; try unfold lmulQ; try unfold x.toM; first | rfl | simp_all | ring | omega | grind | aesop)
