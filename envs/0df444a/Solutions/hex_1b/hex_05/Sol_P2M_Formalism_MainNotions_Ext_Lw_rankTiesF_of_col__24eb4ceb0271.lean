-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Ext_Lw_rankTiesF_of_col__24eb4ceb0271
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:49:28.685372+00:00
-- url     : https://prove2.me/submissions/592cecf7-73d2-41ed-93fb-c3d39c8f5039

import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_ac.hex_bd.Def_Formalism_LocalToGlobal_Columns_InputsWeyl
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Definitions.hex_b8.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwAdmWeyl
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_70.hex_03.Thm_Formalism_MainNotions_Ext_Lw_rankTiesF_of_col
import Theorems.hex_11.hex_e3.Thm_Formalism_MainNotions_Ext_Lw_weyl_dimension_formula_holds
import Theorems.hex_80.hex_8f.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_content_bound_clause
import Theorems.hex_a7.hex_7f.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_levels_pro_g_on_columns


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
namespace Formalism.MainNotions.Ext.Lw
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, ∀ u : (Fm.D x i).what₂.Word,
      ∃ X : StandardLattice.ColRep (Fm.D x i) (Fm.ex x hx i).lev u, StandardLattice.BaseWeightColumnCondition (Fm.D x i) (Fm.ex x hx i).lev u X) :
    RankTiesF Fm := by
  obtain ⟨x0, h⟩ := h
  exact rankTiesF_of_col Fm ⟨x0, fun x hx h0 i =>
    ⟨StandardLattice.HarishChandraReduction.content_bound_clause _ _, StandardLattice.HarishChandraReduction.levels_pro_g_on_columns _ _, weyl_dimension_formula_holds _, h x hx h0 i⟩⟩
end Formalism.MainNotions.Ext.Lw
