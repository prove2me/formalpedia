-- Prove2me | solution 1 for GlobalTheory.UnitDetRoot.exists_unit_detRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:09:42.41215+00:00
-- url     : https://prove2.me/submissions/face0758-4ddd-44a1-8eac-246cb5e39abd

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_84.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDetRoot
import Theorems.hex_04.hex_c8.Thm_GlobalTheory_UnitDetRoot_infPart_sigR_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2a.hex_9e.Thm_GlobalTheory_AdSplit_exists_adele_equiv
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_DetRootCong_exists_idele
import Theorems.hex_c7.hex_eb.Thm_GlobalTheory_DetRootCong_finPart_sigR
import Theorems.hex_b5.hex_10.Thm_GlobalTheory_IdeleParts_integralFiniteAdeles_eq_adelicCompletion_integers
import Theorems.hex_d1.hex_03.Thm_GlobalTheory_MarkDet_det_sub_one_of_cong
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_de.hex_69.Thm_GlobalTheory_OddRoot_exists_root_odd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_RecDict_det_finHom_norm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitDetRoot
namespace GlobalTheory.UnitDetRoot
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (N : ℕ), Odd N → ∀ k ∈ GfC V, (∀ z ∈ Formalism.L2.Pj.latHat V, ∃ y ∈ Formalism.L2.Pj.latHat V, (finHom V k).1.mulVec z - z = N • y) → ∃ x : (AE D)ˣ, FinUnit x ∧ IsDetRoot V k x ∧ ∃ y ∈ intAE D, finPart D (x : AE D) - 1 = N • y := by
  intro D V N hN k hk hu
  obtain ⟨h1, -, h3, h4, -⟩ := GlobalTheory.Member.latHat_eq_hat_and_gram D V
  rw [h1] at hu
  obtain ⟨w, hw, hwe⟩ := GlobalTheory.MarkDet.det_sub_one_of_cong D.host.F _ h3 h4 N hN.pos.ne' _ hu
  rw [← GlobalTheory.IdeleParts.integralFiniteAdeles_eq_adelicCompletion_integers] at hw
  have hn := GlobalTheory.RecDict.det_finHom_norm V k
  obtain ⟨y, y', hy, hy', hyy, hroot, p, hp, hpe⟩ := GlobalTheory.OddRoot.exists_root_odd D N hN _ w hw hwe hn
  obtain ⟨Y, hY1, hY2, hY3⟩ := GlobalTheory.DetRootCong.exists_idele D y y' hyy
  refine ⟨Y, ⟨hY1, hY2 ▸ hy, hY3 ▸ hy'⟩, ?_, p, hp, hY2 ▸ hpe⟩
  have hdet : (finHom V k).1.det = finPart D (matHom V k).1.det := ((finPart D).map_det _).symm
  have hdet' : (infHom V k).1.det = infPart D (matHom V k).1.det := ((infPart D).map_det _).symm
  have hk1 : infHom V k = 1 := hk
  rw [hk1, Units.val_one, Matrix.det_one] at hdet'
  obtain ⟨e, he, -⟩ := GlobalTheory.AdSplit.exists_adele_equiv D.host.F D.host.E
  apply e.injective
  refine Prod.ext (((he _).1.trans ?_).trans (he _).1.symm) (((he _).2.trans ?_).trans (he _).2.symm)
  · change infPart D (Y : AE D) = infPart D ((matHom V k).1.det * sigR (AF D.host.F) D.sp.cm.sig (Y : AE D))
    rw [RingHom.map_mul, ← hdet', infPart_sigR_one D _ hY1, hY1, mul_one]
  · change finPart D (Y : AE D) = finPart D ((matHom V k).1.det * sigR (AF D.host.F) D.sp.cm.sig (Y : AE D))
    rw [RingHom.map_mul, ← hdet, GlobalTheory.DetRootCong.finPart_sigR, hY2]
    exact hroot
end GlobalTheory.UnitDetRoot
