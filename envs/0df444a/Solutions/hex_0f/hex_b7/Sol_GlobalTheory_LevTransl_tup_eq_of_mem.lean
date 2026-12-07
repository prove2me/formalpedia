-- Prove2me | solution 1 for GlobalTheory.LevTransl.tup_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:08.009304+00:00
-- url     : https://prove2.me/submissions/2329d5b1-9cb0-466e-908a-4891fbe959a4

import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Theorems.hex_1e.hex_64.Thm_GlobalTheory_LevTransl_fE_mul
import Theorems.hex_c2.hex_bb.Thm_GlobalTheory_LevTransl_fE_inv
import Theorems.hex_e8.hex_c8.Thm_GlobalTheory_LevTransl_mem_levJ_iff
import Theorems.hex_35.hex_96.Thm_GlobalTheory_LevTransl_mem_lev_princ
import Theorems.hex_5c.hex_9d.Thm_GlobalTheory_LevTransl_parLev_of_levJ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
namespace GlobalTheory.LevTransl
theorem _root_.solution {u v : Bridge.Gf S} (hu : u ∈ B.levJ ψ) (hv : v ∈ B.levJ ψ)
    (h : u⁻¹ * v ∈ (GlobalTheory.FlatVecSum.princ B).levJ ψ) :
    rTup B.F.βS (B.levS ψ) (fE u) = rTup B.F.βS (B.levS ψ) (fE v) := by
  have h1 := ((mem_lev_princ B ψ _).1 ((mem_levJ_iff _ ψ _).1 h)).2
  rw [fE_mul, fE_inv, rTup_mul (inv_mem (parLev_of_levJ hu)) (parLev_of_levJ hv), rTup_inv (parLev_of_levJ hu)] at h1
  exact inv_mul_eq_one.1 h1
end GlobalTheory.LevTransl
