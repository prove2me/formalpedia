-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LThCoef.thS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:50.056952+00:00
-- url     : https://prove2.me/submissions/aefe9220-63c9-4a78-b828-a006609209d2

import Definitions.hex_10.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoefB
import Definitions.hex_a0.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoef
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_fe.hex_24.Thm_GlobalTheory_CompanionTheory_ThetaCoefND_continuous_pairH
import Theorems.hex_31.hex_d3.Thm_GlobalTheory_CompanionTheory_ThetaCoefND_pairH_ne_zero
import Theorems.hex_a5.hex_6c.Thm_GlobalTheory_CompanionTheory_ThetaCoefND_setIntegral_pairH
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_c9.hex_13.Thm_PositivityTheory_Rg_Rsw_L_LThCoef_exch
import Theorems.hex_71.hex_fa.Thm_PositivityTheory_Rg_Rsw_L_LThCoef_ip_inv
import Theorems.hex_8c.hex_38.Thm_PositivityTheory_Rg_Rsw_L_LThCoef_pch_rat
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThCoef
open GlobalTheory.CompanionTheory.SiegelND (pairH)
open GlobalTheory.CompanionTheory.ThetaCoefND (gramOf continuous_pairH pairH_ne_zero setIntegral_pairH)
open GlobalTheory.CompanionTheory.HermPoisson (ofHermE)
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LThCoef
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsCharAF D.host.F ψ) {W : HSp D} {n : ℕ} {m : Measure (GA D W)}
    {𝓕 : Set (GA D W)} {Ψ : Mx D W.rank n → ℂ} (hvol : m 𝓕 < ⊤) (hΨ : Continuous Ψ) {C : ℝ≥0}
    (hC : ∀ h : GA D W, ∑' x : Sp W n, ‖Ψ (mm (mt W h⁻¹) (rat x.1))‖ₑ ≤ C) (x : hermA D n) :
    thS W m 𝓕 (fun X => pch ψ x.1 (ip W X X) * Ψ X) =
      ∑' y : Sp W n, pairH ψ (ofHermE (gramOf W y.1)).1 x * co W m 𝓕 Ψ y.1 := by
  obtain ⟨-, hψn, -, -⟩ := hψ
  have hnorm : ∀ y : Sp W n, ‖pairH ψ (ofHermE (gramOf W y.1)).1 x‖ = 1 := fun y => hψn _
  have key : ∀ (h : GA D W) (y : Sp W n),
      pch ψ x.1 (ip W (mm (mt W h⁻¹) (rat y.1)) (mm (mt W h⁻¹) (rat y.1))) * Ψ (mm (mt W h⁻¹) (rat y.1)) =
        pairH ψ (ofHermE (gramOf W y.1)).1 x * Ψ (mm (mt W h⁻¹) (rat y.1)) := by
    intro h y
    rw [ip_inv]
    exact congrArg (· * Ψ (mm (mt W h⁻¹) (rat y.1))) (pch_rat ψ x (gramOf W y.1))
  calc thS W m 𝓕 (fun X => pch ψ x.1 (ip W X X) * Ψ X)
      = ∫ h in 𝓕, ∑' y : Sp W n, pch ψ x.1 (ip W (mm (mt W h⁻¹) (rat y.1)) (mm (mt W h⁻¹) (rat y.1))) *
          Ψ (mm (mt W h⁻¹) (rat y.1)) ∂m := rfl
    _ = ∫ h in 𝓕, ∑' y : Sp W n, pairH ψ (ofHermE (gramOf W y.1)).1 x * Ψ (mm (mt W h⁻¹) (rat y.1)) ∂m := by
        congr 1
        funext h
        congr 1
        funext y
        exact key h y
    _ = _ := exch hvol hΨ hC (fun y : Sp W n => pairH ψ (ofHermE (gramOf W y.1)).1 x) hnorm
end PositivityTheory.Rg.Rsw.L.LThCoef
