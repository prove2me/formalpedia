-- Prove2me | solution 1 for GlobalTheory.ArcBasisIndep.eigBasis_powerSeries_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:51:31.434018+00:00
-- url     : https://prove2.me/submissions/a29656ae-b3cd-4f9b-bfcd-f624dfa0b501

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_a6.hex_6d.Thm_GlobalTheory_ArcBasisIndep_eig_iff_coeff
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_ArcBasisIndep_comb_iff_coeff
import Theorems.hex_fd.hex_50.Thm_GlobalTheory_ArcBasisIndep_eig_const_iff
import Theorems.hex_22.hex_00.Thm_GlobalTheory_ArcBasisIndep_comb_const_iff
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open Matrix
variable {A : Type} [CommRing A] {g m : ℕ}
namespace GlobalTheory.ArcBasisIndep
theorem _root_.solution {I : Type} (M : I → Matrix (Fin g) (Fin g) A) (r : I → A) (U : Fin m → Fin g → A) :
    (∀ w : Fin g → PowerSeries A, (∀ x, w ᵥ* (M x).map (PowerSeries.C (R := A)) = PowerSeries.C (R := A) (r x) • w) →
      ∃! cf : Fin m → PowerSeries A, w = ∑ k, cf k • fun j => PowerSeries.C (R := A) (U k j)) ↔
    ∀ z : Fin g → A, (∀ x, z ᵥ* M x = r x • z) → ∃! cf : Fin m → A, z = ∑ k, cf k • U k := by
  refine ⟨fun H z hz => ?_, fun H w hw => ?_⟩
  · obtain ⟨cf, h, hu⟩ := H _ fun x => (eig_const_iff _ _ z).2 (hz x)
    refine ⟨fun k => PowerSeries.coeff 0 (cf k), ?_, fun c hc => funext fun k => ?_⟩
    · simpa using (comb_iff_coeff U cf _).1 h 0
    · rw [← hu _ ((comb_const_iff U c z).2 hc)]
      simp
  · choose c hc hu using fun n => H _ fun x => (eig_iff_coeff _ _ w).1 (hw x) n
    refine ⟨fun k => PowerSeries.mk fun n => c n k, (comb_iff_coeff U _ w).2 fun n => ?_,
      fun cf h => funext fun k => PowerSeries.ext fun n => ?_⟩
    · simpa only [PowerSeries.coeff_mk] using hc n
    · rw [PowerSeries.coeff_mk, ← hu n _ ((comb_iff_coeff U cf w).1 h n)]
end GlobalTheory.ArcBasisIndep
