-- Prove2me | solution 1 for UpperTheory.Lit.Dz.genSph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:34:43.918884+00:00
-- url     : https://prove2.me/submissions/65509195-9cf8-44ed-9519-b5f4a64b0630

import Definitions.hex_8d.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_NarrowBigHolds
import Definitions.hex_bc.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MultiIrr
import Definitions.hex_a3.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DzNarrow
import Theorems.hex_e2.hex_6f.Thm_UpperTheory_Lit_Dz_genA_free
import Theorems.hex_88.hex_37.Thm_DiscreteGroups_sglob_DzType_cellVec_fixed
import Theorems.hex_ee.hex_d1.Thm_DiscreteGroups_sglob_DzType_exists_cell_functional
import Theorems.hex_b2.hex_4f.Thm_DiscreteGroups_sglob_DzType_lowS_KO
import Theorems.hex_b2.hex_b3.Thm_DiscreteGroups_sglob_DzType_lowS_diag
import Theorems.hex_e3.hex_2b.Thm_DiscreteGroups_sglob_DzType_lowS_one
import Theorems.hex_a5.hex_e8.Thm_DiscreteGroups_sglob_DzType_lowS_upper
import Theorems.hex_7d.hex_dc.Thm_DiscreteGroups_sglob_DzType_psi_of_lifts
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_78.hex_d1.Thm_P2M_DiscreteGroups_sglob_DzType_fixed_ne_bot_of_equiv__737004eb4b3d
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands Matrix DiscreteGroups.sglob.DzType
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Dz
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Lit.Dz
theorem _root_.solution : GenSph := by
  intro E _ _ w g _ i hi ψ₀ _ ψ hψc hL m
  obtain ⟨hirr, hsph, hcen⟩ := genA_free (w.adicCompletion E) m
  let τ₀ : IrrRep (GL (Fin m) (w.adicCompletion E)) :=
    ⟨PS (w.adicCompletion E) m, psOne (w.adicCompletion E) m, isSmooth_parInd _ _, hirr⟩
  refine ⟨τ₀, 1, ?_, hcen, ?_⟩
  · obtain ⟨φ⟩ := IrrRep.nonempty_equiv_rep τ₀
    exact fixed_ne_bot_of_equiv' φ.symm hsph
  · obtain ⟨l, hl, hlv⟩ := exists_cell_functional (lowS_one i hi m) (lowS_KO i hi m) (lowS_upper i hi m)
      (lowS_diag i hi m) ψ hψc (psi_of_lifts i hi hL)
    exact ⟨l, cellVec (lowS_one i hi m) (lowS_diag i hi m), hl, hlv, fun x hx =>
      cellVec_fixed (lowS_one i hi m) (lowS_diag i hi m) ⟨x, hx, rfl⟩⟩
end UpperTheory.Lit.Dz
