-- Prove2me | solution 1 for GlobalTheory.BaseChangeClosing.conclusion1_of_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:31:53.654014+00:00
-- url     : https://prove2.me/submissions/22b03fd8-7f8b-48ad-9727-56bee681589e

import Mathlib
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecT
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_8d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalOfLocalLanglandsStatement
import Definitions.hex_54.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryOfLocalLanglandsStatement
import Definitions.hex_59.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatakeStatement
import Definitions.hex_e0.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfHyp
import Theorems.hex_b6.hex_0e.Thm_GlobalTheory_DefiniteBCFrozen_baseChangeDefinite_of_cmDatum_recLaws
import Theorems.hex_bc.hex_07.Thm_GlobalTheory_DiscreteSpectrumCM_discreteSpectrum_of_discreteSpectrumGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d3.hex_36.Thm_GlobalTheory_T_cuspidal_of_local_langlands
import Theorems.hex_67.hex_3e.Thm_GlobalTheory_T_rec_product_speh_satake
import Theorems.hex_4a.hex_25.Thm_GlobalTheory_T_unitary_of_local_langlands


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeClosing
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
namespace GlobalTheory.BaseChangeClosing
theorem _root_.solution : GlobalTheory.Published.BaseChangeDefiniteUnitary → GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
    GlobalTheory.Published.DiscreteSpectrumGL → GlobalTheory.Published.GenericUnitaryDualGL → GlobalTheory.Published.StandardCosocleGL →
    ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (T : GlobalTheory.RowTie.WDTie D.nd D.naut) (A : AUSide D),
      CGTrue hL D T → AUTrue hL D T A → SphericalInertData.Conclusion1 D := by
  intro hNT hB hMW hGU hSC hL D T A hCG hAU
  obtain ⟨hP, hS, hSat⟩ := GlobalTheory.T.rec_product_speh_satake hGU hSC hL D.nd D.naut T
  exact GlobalTheory.DefiniteBCFrozen.baseChangeDefinite_of_cmDatum_recLaws D (recT T hL) hNT hB
    (GlobalTheory.DiscreteSpectrumCM.discreteSpectrum_of_discreteSpectrumGL hMW D.host.E) hP hS hSat
    (GlobalTheory.T.cuspidal_of_local_langlands hL D T hCG) (GlobalTheory.T.unitary_of_local_langlands hL D T A hAU)
end GlobalTheory.BaseChangeClosing
