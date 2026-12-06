-- Prove2me | solution 1 for DiscreteGroups.T1.G.mp_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:05.592929+00:00
-- url     : https://prove2.me/submissions/752b5d61-67a0-4967-917c-c653dc3c112c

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
namespace DiscreteGroups.T1.G
theorem _root_.solution (D : Dom E n 0) : MeasurePreserving (fun x : H E n 0 => x.1) D.μ (muG D) :=
  ⟨measurable_eH_symm, rfl⟩
end DiscreteGroups.T1.G
