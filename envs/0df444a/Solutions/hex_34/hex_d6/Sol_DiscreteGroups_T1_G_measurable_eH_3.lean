-- Prove2me | solution 3 for DiscreteGroups.T1.G.measurable_eH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:08:04.317566+00:00
-- url     : https://prove2.me/submissions/8f84e446-9243-4ab6-b9a5-70329b7d9a49

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] borelSpace_H
theorem solution : Measurable (eH (E := E) (n := n)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
