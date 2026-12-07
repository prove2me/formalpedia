-- Prove2me | solution 1 for GlobalTheory.AcrisK.Ev.gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:26:34.255489+00:00
-- url     : https://prove2.me/submissions/3bf97f1d-b12e-4abe-af46-e64784c4be33

import Mathlib
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Theorems.hex_b8.hex_58.Thm_GlobalTheory_AcrisK_galC_ofA
import Theorems.hex_0b.hex_65.Thm_GlobalTheory_AcrisK_galB_toB
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_AcrisK_galB_inK
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_BKReal_BKFunctor_map_id
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.DiscEval
open GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AcrisK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
variable {K}
variable (K)
variable {K}
namespace GlobalTheory.AcrisK
namespace Ev
theorem _root_.solution (g : ↥(GK K)) {L : PowerSeries ↥K.1} {x : AK K} {y : BK K} (h : Ev L x y) :
    Ev L (gal K g x) (galB g y) := by
  have := IsEval.map (i' := toB K) (κ' := inK K) (galB g) (RingHom.id _) (fun z => ⟨_, galB_toB g z⟩) (galB_inK g) h
  rwa [PowerSeries.map_id, galB_toB, galC_ofA] at this
end Ev
end GlobalTheory.AcrisK
