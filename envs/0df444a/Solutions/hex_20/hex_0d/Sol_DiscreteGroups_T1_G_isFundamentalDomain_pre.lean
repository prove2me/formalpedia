-- Prove2me | solution 1 for DiscreteGroups.T1.G.isFundamentalDomain_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:39:48.225289+00:00
-- url     : https://prove2.me/submissions/71abf244-ac42-4463-ab1e-d48e11d9f804

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Theorems.hex_7d.hex_d1.Thm_DiscreteGroups_T1_G_mp_eH
import Theorems.hex_8f.hex_e4.Thm_DiscreteGroups_T1_G_eR_bijective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
theorem _root_.solution (D : Dom E n 0) :
    IsFundamentalDomain (ratGL E n).range ((eH (E := E) (n := n)) ⁻¹' D.F) (muG D) :=
  D.fd.preimage_of_equiv (mp_eH D).quasiMeasurePreserving eR_bijective fun δ x => by
    change (((δ : H E n 0).1 * x, 1) : H E n 0) = (δ : H E n 0) * (x, 1)
    exact Prod.ext rfl (GL_zero_subsingleton _ _)
end DiscreteGroups.T1.G
