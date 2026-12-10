-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.Re.baseChangeDefinite_of_cmDatum_recLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:49:06.361992+00:00
-- url     : https://prove2.me/submissions/145c6f40-37bd-4940-b0e9-bde5a90dbbf1

import Definitions.hex_54.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BcSpeh
import Definitions.hex_e0.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeOfHyp
import Definitions.hex_72.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_DiscreteSpectrumUnitarity_BaseChangeDefiniteOfCmDatumRecLaws
import Theorems.hex_ba.hex_7b.Thm_PositivityTheory_Rg_Rs_Re_bcAt
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_DefiniteBCFrozen_isBC_of_isBaseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.Re
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
attribute [local instance] host_isCMField
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions
namespace PositivityTheory.Rg.Rs.Re
theorem _root_.solution : ∀ (D : D7) (rc : RecMap D.naut), GlobalTheory.Published.BaseChangeDefiniteUnitary →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible → DiscreteSpectrumReg D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspRead rc → UnitaryRead D.nbc rc → SphericalInertData.Conclusion1 D := by
  intro D rc hNT hB hMW hP hS hSat hC hU _ _ j h1 h2 _ _ π hπ
  obtain ⟨Pa, hPa⟩ := bcAt D.nbc rc hNT hB hMW hP hS hSat hC hU j h1 h2 π hπ
  exact ⟨Pa, GlobalTheory.DefiniteBCFrozen.isBC_of_isBaseChange hPa⟩
end PositivityTheory.Rg.Rs.Re
