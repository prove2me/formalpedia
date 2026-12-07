-- Prove2me | solution 1 for GlobalTheory.LevTransl.tup_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:51.28652+00:00
-- url     : https://prove2.me/submissions/0f1d50cf-648a-4691-a709-90c78e619a6e

import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Theorems.hex_88.hex_3e.Thm_GlobalTheory_LevTransl_fE_finPt
import Theorems.hex_0f.hex_b7.Thm_GlobalTheory_LevTransl_tup_eq_of_mem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_24.hex_35.Thm_GlobalTheory_ExportSeries_Base_finPt_mem_levJ
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_63.hex_a9.Thm_GlobalTheory_ParahoricLift_exists_lift_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_45.hex_17.Thm_GlobalTheory_TypeSupportLift_exists_isBaseFrame
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LevTransl
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.DualType Matrix
variable {B : Base S T} {ψ : Twist D Circle}
variable {F : Finset (Bridge.Gf S)} (hF : ∀ u ∈ F, u ∈ B.levJ ψ)
  (hU : ∀ κ ∈ B.levJ ψ, ∃! u, u ∈ F ∧ u⁻¹ * κ ∈ (GlobalTheory.FlatVecSum.princ B).levJ ψ)
include hF hU
namespace GlobalTheory.LevTransl
theorem _root_.solution (hB : B.Good) (hQ : B.admitted ψ.Q) {p : G0 B.G.Pg T.rank} (hp : p ∈ B.G.P.H) :
    ∃ u ∈ F, rTup B.F.βS (B.levS ψ) (fE u) = p := by
  obtain ⟨N, hN⟩ := GlobalTheory.TypeSupportLift.exists_isBaseFrame hB.frame.frS hB.frame.sdS
  obtain ⟨R, h1, h2, hR⟩ := hQ.1.split
  obtain ⟨-, κ, -, hall⟩ := GlobalTheory.ParahoricLift.exists_lift_prod S B.F.βS (B.levS ψ) B.F.ΛS N hN
    (fun PP hP PP' hP' => GlobalTheory.ExportType.not_isConjPl_of_splitSet hR (h1 hP) (by rcases hP' with h | h; exacts [h1 h, h2 h]))
    hQ.1.disj p
  obtain ⟨hκ, -⟩ := hall Finset.univ.toList (Finset.nodup_toList _) fun PP => Finset.mem_toList.2 (Finset.mem_univ PP)
  have hkJ : finPt S (List.map κ Finset.univ.toList).prod ∈ B.levJ ψ :=
    (B.finPt_mem_levJ ψ hκ.1).2 ⟨hκ.1, hκ.2.1, by rw [hκ.2.2]; exact hp⟩
  obtain ⟨u, ⟨huF, hu⟩, -⟩ := hU _ hkJ
  refine ⟨u, huF, ?_⟩
  rw [tup_eq_of_mem (hF u huF) hkJ hu, fE_finPt, hκ.2.2]
end GlobalTheory.LevTransl
