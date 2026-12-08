-- Prove2me | solution 1 for GlobalTheory.HtWittLow.eventually_nFin_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:22:07.741591+00:00
-- url     : https://prove2.me/submissions/87da14c5-7b85-4453-ae24-a80888271fad

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_a2.hex_13.Thm_GlobalTheory_HtWittLow_eventually_nFin_le_one
import Theorems.hex_66.hex_33.Thm_GlobalTheory_HtWittLow_nFin_mul_le
import Theorems.hex_3f.hex_83.Thm_GlobalTheory_HtWittLow_nFin_one
import Theorems.hex_47.hex_ad.Thm_CompanionTheory_D_gk_RF_Covers_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_b4.hex_44.Thm_PIW_AdelClassFin_FinCl_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.UG IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.AdelicU GlobalTheory.HtOrth Filter
open scoped TensorProduct NNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m k ρ : ℕ} (g : GL (Fin m) (AE D)) (e : Mx D m ρ) (i₀ : Mx D m k) (x : Fin k → AE D) (r : Fin ρ ⊕ Unit → Fin m)
namespace GlobalTheory.HtWittLow
theorem _root_.solution {z : AE D} (hz : IsUnit z) : ∀ᶠ v in cofinite, nFin v z = 1 := by
  obtain ⟨z', hz'⟩ := hz.exists_right_inv
  refine ((eventually_nFin_le_one z).and (eventually_nFin_le_one z')).mono fun v hv => le_antisymm hv.1 ?_
  have := nFin_mul_le v z z'
  rw [hz', nFin_one] at this
  exact this.trans (mul_le_of_le_one_right' hv.2)
end GlobalTheory.HtWittLow
