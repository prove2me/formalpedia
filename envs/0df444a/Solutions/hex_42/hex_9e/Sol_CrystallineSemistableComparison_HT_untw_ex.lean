-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.untw_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:41.381475+00:00
-- url     : https://prove2.me/submissions/9d02bfd6-a0e3-49df-8553-857f15aa17c1

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_1a.hex_b6.Thm_CrystallineSemistableComparison_E_Main_redRoot
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_db.hex_18.Thm_GlobalTheory_CompanionTheory_FUntwPf_vn_red
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_EtC_RedCoef_a11
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (r : Roots l) (M : Model l K) (x : Hl l (sch.obj (gb M)) ((2 : ℕ) : ℤ) 1) :
    ∃ v : Hl l (sch.obj (gb M)) ((2 : ℕ) : ℤ) 0,
      ∀ n, v.1 n = GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) n (x.1 n) (rootClass (-1) (r.zetaX M n)) := by
  have hv : ∀ k, red (l ^ (k + 1)) (l ^ k) (sch.obj (gb M)) ((2 : ℕ) : ℤ) 0
      (GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) (k + 1) (x.1 (k + 1)) (rootClass (-1) (r.zetaX M (k + 1)))) =
      GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) k (x.1 k) (rootClass (-1) (r.zetaX M k)) := by
    intro k
    have h1 : red (l ^ (k + 1)) (l ^ k) (sch.obj (gb M)) ((2 : ℕ) : ℤ) 1 (x.1 (k + 1)) = x.1 k := x.2 k
    have h2 : red (l ^ (k + 1)) (l ^ k) (sch.obj (gb M)) ((0 : ℕ) : ℤ) (-1) (rootClass (-1) (r.zetaX M (k + 1))) =
        rootClass (-1) (r.zetaX M k) := (GlobalTheory.CompanionTheory.FRootCls.rootSys etIn.op etIn.red redRoot r M (-1)).2 k
    exact (GlobalTheory.CompanionTheory.FUntwPf.vn_red etIn.a11 _ k _ _).trans (congrArg₂ (GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) k) h1 h2)
  exact ⟨⟨fun k => GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) k (x.1 k) (rootClass (-1) (r.zetaX M k)), hv⟩, fun _ => rfl⟩
end CrystallineSemistableComparison.HT
