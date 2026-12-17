-- Prove2me | solution 1 for GlobalTheory.DiagAH.diagFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:46:54.004233+00:00
-- url     : https://prove2.me/submissions/566bbaff-8a08-4365-b0d9-a846fd3e56a6

import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_2c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformizationStatement
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertRealMultiplicationStatement
import Definitions.hex_4c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalFrameStatement
import Theorems.hex_f3.hex_8b.Thm_GlobalTheory_DiagAH_eq_diagonal_of_comm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_bb.hex_66.Thm_GlobalTheory_T_appell_humbert_real_multiplication
import Theorems.hex_e2.hex_76.Thm_GlobalTheory_T_exists_appell_humbert_uniformization
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DiagAH
namespace GlobalTheory.DiagAH
theorem _root_.solution : DiagFrame := by
  intro F _ _ _ 𝔠 X c hc u e he hact
  obtain ⟨u', Hm, χ, hex, hAH⟩ := GlobalTheory.T.exists_appell_humbert_uniformization F 𝔠 X c hc u
  have hact' : ∀ (a : 𝓞 F) w, u'.ex (fun j ↦ e j (a : F) * w j) = u'.ex w ≫ X.rm.act a := by
    rw [hex]; exact hact
  have hsym := GlobalTheory.T.appell_humbert_real_multiplication F 𝔠 X c hc u' e hact' Hm χ hAH
  have hdiag := eq_diagonal_of_comm Hm hAH.1 e he hsym
  refine ⟨u', fun j ↦ (Hm j j).re, hex, χ, ?_⟩
  rw [← hdiag]
  exact hAH
end GlobalTheory.DiagAH
