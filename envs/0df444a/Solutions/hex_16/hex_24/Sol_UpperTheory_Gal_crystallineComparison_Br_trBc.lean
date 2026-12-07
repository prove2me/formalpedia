-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.Br.trBc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:31:11.315745+00:00
-- url     : https://prove2.me/submissions/910dffae-4324-4f26-bef8-1ced8e2035a7

import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcSplits
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_f3.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_BcSplits
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_de.hex_6c.Thm_UpperTheory_Gal_G3_pBcSplits
import Theorems.hex_aa.hex_53.Thm_UpperTheory_Gal_G3_pIsoPts
import Theorems.hex_c3.hex_fe.Thm_UpperTheory_Gal_G3_pPtsOfSplits
import Theorems.hex_40.hex_3d.Thm_UpperTheory_Gal_G3_pSplitsBasic
import Theorems.hex_22.hex_85.Thm_UpperTheory_Gal_G3_pSplitsPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.G3
private theorem bcSplits : BcSplits :=
  pBcSplits (pSplitsBasic (pSplitsPts pIsoPts) pPtsOfSplits)
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.G3
namespace UpperTheory.Gal.crystallineComparison.Br
theorem _root_.solution :
    UpperTheory.Gal.crystallineComparison.Br.TrBc := by
  intro B B' R _ T g Z Y p q s _ _ hs tr htr W r c hc J _ σ hσ hsp x
  exact htr _ (pullback.snd r g) (UpperTheory.Gal.G3.bcMap g c hc) (bcMap_snd g c hc) J
    (fun j ↦ UpperTheory.Gal.G3.bcMap g (σ j) ((hσ j).trans rfl)) (fun j ↦ bcMap_snd g (σ j) _)
    ((bcSplits g p q r s hs c hc J σ hσ).2.2 hsp) x
end UpperTheory.Gal.crystallineComparison.Br
