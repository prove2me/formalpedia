-- Prove2me | solution 1 for P2M_GlobalTheory_AinfK__O_intToOC_1d6044982c3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:39.915208+00:00
-- url     : https://prove2.me/submissions/2a90e654-c905-4fce-9b50-2dbad09c0aff

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_AinfK_sigO_coe_pt
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671
import Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
namespace GlobalTheory.AinfK
theorem _root_.solution (g : ↥(GK K)) (c : ↥(OL K)) : Per.σO (g : GQ l) (intToOC K c) = intToOC K c :=
  Subtype.ext ((sigO_coe_pt l (g : GQ l) _).trans ((GlobalTheory.RingBasics.σC_coe (g : GQ l) _).trans (congrArg _
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (c : ↥K.1).2))))
end GlobalTheory.AinfK
