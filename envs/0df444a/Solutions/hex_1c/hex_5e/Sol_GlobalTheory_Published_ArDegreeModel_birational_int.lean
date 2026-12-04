-- Prove2me | solution 1 for GlobalTheory.Published.ArDegreeModel.birational_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:19:57.282105+00:00
-- url     : https://prove2.me/submissions/934bbbda-e8e8-45b7-b386-113ebdf92786

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ArDegreeModel
namespace GlobalTheory.Published.ArDegreeModel
theorem _root_.solution (t : ℝ) : IsArithVar (𝟙 (Sp ℤ)) 0 ∧ ((⊤ : (Sp ℤ).Opens) : Set (Sp ℤ)).Nonempty ∧
    IsIso (𝟙 (Sp ℤ) ∣_ ⊤) ∧ (ArithBase.trivShift t).IsSelfInter t ∧
    ((ArithBase.trivShift t).pull (𝟙 _) (Category.id_comp _)).IsSelfInter t :=
  ⟨ArithBase.isArithVar_int, ⟨genericPoint _, trivial⟩, inferInstance, ArithBase.isSelfInter_trivShift t,
    ArInt.Model.IsConst.isSelfInter fun i => ⟨fun _ => Set.mem_iInter.2 fun _ => trivial, fun σ y =>
      (((ArithBase.trivShift t).φ σ).pull_φ _ _ i y).trans (zero_add _)⟩⟩
end GlobalTheory.Published.ArDegreeModel
