-- Prove2me | solution 3 for GlobalTheory.ConjModelTr.csm_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:01.44595+00:00
-- url     : https://prove2.me/submissions/3e404421-b72e-4ea8-8e46-34196822b505

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_e1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexConjugationMapsMultiplicitySpace
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelConjugateTransfer
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ConjModelTr
open GlobalTheory.ConjDS
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem solution (θ : InfFam D) (M : DSModel V S) (τ : D.what₂.Tau) (w : (conjModel M).sm τ) :
    ((csm θ M τ w : M.sm τ) : M.H τ) = cM M τ (w : (conjModel M).H τ) := by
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
  | (try unfold conjModel; first | rfl | simp_all | ring | omega | grind | aesop)
