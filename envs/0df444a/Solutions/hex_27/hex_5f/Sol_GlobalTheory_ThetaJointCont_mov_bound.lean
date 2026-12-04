-- Prove2me | solution 1 for GlobalTheory.ThetaJointCont.mov_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:49:50.183177+00:00
-- url     : https://prove2.me/submissions/72f22719-76a8-45a6-844d-2de76d648bf2

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrientedWeilDatumOfAdelicWeilRepTheta
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnSwap
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Theorems.hex_f5.hex_6c.Thm_P2M_GlobalTheory_ThetaJointCont_continuous_mov__ae5201ecad24
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
open GlobalTheory GlobalTheory.ThetaJointCont
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace GlobalTheory.ThetaJointCont
theorem _root_.solution (hθ : IsInfFam θ) (p₀ : GA D S × GA D T) {K : Set (RW T S)} (hK : IsCompact K) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, ‖mov θ p.1⁻¹ p.2⁻¹ z‖ ≤ ρ := by
  have hc := continuous_mov₂ (S := S) (T := T) hθ
  obtain ⟨κ, hκ⟩ := hK.exists_bound_of_continuousOn (hc.comp (Continuous.prodMk_right p₀)).continuousOn
  refine ⟨max 1 (κ + 1), le_max_left _ _, hK.eventually_forall_of_forall_eventually fun z hz => ?_⟩
  have : ∀ᶠ y in 𝓝 (p₀, z), ‖mov θ y.1.1⁻¹ y.1.2⁻¹ y.2‖ < κ + 1 :=
    hc.norm.continuousAt.eventually_lt continuousAt_const ((hκ z hz).trans_lt (lt_add_one κ))
  exact this.mono fun y hy => hy.le.trans (le_max_right _ _)
end GlobalTheory.ThetaJointCont
