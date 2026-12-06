-- Prove2me | solution 2 for GlobalTheory.MomT.ThShape.coc_neg_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:48:48.944171+00:00
-- url     : https://prove2.me/submissions/8341915a-9439-400f-a9ea-b9e1380ae6d3

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Theorems.hex_1a.hex_c9.Thm_GlobalTheory_T_weylHeisenbergOperator_calculus_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.MomT.ThShape
theorem _root_.solution (t s : HomE X.E a b) : coc A (-t) (t - s) = coc A t s - coc A t t := by
  have h := (GlobalTheory.T.weylHeisenbergOperator_calculus_rational X A a b).2.2.2.1
  have h0 : coc A 0 (t - s) = 0 := by
    have := (h 0 0 (t - s)).1
    rw [add_zero] at this
    linarith
  have h1 := (h (-t) t (t - s)).1
  have h2 := (h t (t - s) s).2.1
  rw [neg_add_cancel, h0] at h1
  rw [sub_add_cancel] at h2
  linarith
end GlobalTheory.MomT.ThShape
