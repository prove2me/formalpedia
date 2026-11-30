-- Prove2me | solution 1 for GlobalTheory.CuspSqInt.cusp_l2_and_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:49:39.16032+00:00
-- url     : https://prove2.me/submissions/9960a76f-6efb-4b91-9785-75e9d072c8b0

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_1d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspL2AndDefinite
import Theorems.hex_46.hex_9d.Thm_GlobalTheory_CuspSqInt_adelMeas_of_aut
import Theorems.hex_51.hex_e5.Thm_GlobalTheory_CuspSqInt_aeDom_of_aut
import Theorems.hex_f6.hex_74.Thm_GlobalTheory_CuspSqInt_volPair_of_tie
import Theorems.hex_d4.hex_e6.Thm_GlobalTheory_CuspSqInt_quotSupp_of
import Theorems.hex_9c.hex_69.Thm_GlobalTheory_CuspSqInt_adel_leftInv_triv
import Theorems.hex_fc.hex_a7.Thm_GlobalTheory_CuspSqInt_adelCont_of
import Theorems.hex_78.hex_27.Thm_Formalism_L2_Pj_cusp_L2_of_measurable
import Theorems.hex_66.hex_0d.Thm_Formalism_L2_Pj_dict_dom_of
import Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Pj_finVol_of_volTie
import Theorems.hex_09.hex_db.Thm_Formalism_L2_Pj_l2Def_of_cusp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
noncomputable section
open GlobalTheory GlobalTheory.CuspSqInt
open MeasureTheory
open scoped Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CuspSqInt
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (σ : c.F →+* ℂ) (V : HSp D) (dict : GA D V → Σ k, Frame ((U σ).X k).Ψ r) (mu : GA D V → ℂ) (Kf : Subgroup (GA D V)) (th : ∀ k, ((U σ).X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (hr : V.rank = r), VolTieG D → V.SigOK → GoodEmb c σ → (∀ k la γ, ((U σ).X k).χ la γ = 1) → DictIsUnif V dict Kf th hr → MuUnit V dict mu → Continuous mu → (∀ g₀ : GA D V, ∃ N ∈ 𝓝 g₀, ∃ (k : _) (x : GA D V → Frame ((U σ).X k).Ψ _), ContinuousOn x N ∧ ∀ g ∈ N, x g ∈ ((U σ).X k).dom ∧ ∃ γ ∈ ((U σ).X k).Γ, dict g = ⟨k, lact γ (x g)⟩) → SupDef Xo c U → ∃ h : CuspL2 U σ V dict mu, L2DefiniteCuspForms U σ V dict mu h := by
  intro D H Dw l Xo c r U σ V dict mu Kf th hr hT hs hσ hχ hd hm hmc hL hsup
  have hA : AdelAut V dict mu := fun la P hP =>
    ⟨adel_leftInv_triv hχ hd.1 hd.2.2.2.1 hm la hP, adelCont_of hχ hL hmc la P hP⟩
  have h := cusp_L2_of_measurable hσ (dict_dom_of hd) hm (adelMeas_of_aut Xo c hA)
  exact ⟨h, l2Def_of_cusp hσ hsup (aeDom_of_aut Xo c hA
    (quotSupp_of V (finVol_of_volTie hT V hs) (volPair_of_tie hT V hs)) hm hd) h⟩
end GlobalTheory.CuspSqInt
