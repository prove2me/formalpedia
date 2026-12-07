-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexBound.bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:14.370764+00:00
-- url     : https://prove2.me/submissions/26652ca1-1ae8-41fb-ae45-3c5e9b26bf85

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBounded
import Definitions.hex_11.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegral
import Definitions.hex_19.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedLocalThetaCoefficient
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d3.hex_40.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_continuous_charInv
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_CompanionTheory_BaseChangeFunctionalEquation_isUnit1_cAt
import Theorems.hex_3a.hex_c9.Thm_GlobalTheory_CompanionTheory_CtMeas_norm_ct
import Theorems.hex_e8.hex_10.Thm_GlobalTheory_CompanionTheory_RankinQ_isStd_local
import Theorems.hex_65.hex_22.Thm_GlobalTheory_CompanionTheory_SplitPi_sPiRep
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_64.hex_03.Thm_GlobalTheory_T_split_weil_action_torus_equivariant
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexBound
namespace GlobalTheory.CompanionTheory.FexBound
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → ∀ (g : GL (Fin 2) (Qv v)) (ξ : K), ∃ C : ℝ, ∀ x, ‖fL L g ξ x‖ ≤ C := by
  intro K _ _ _ c v L hok g ξ
  cases L with
  | @sp w₁ w₂ h₁ h₂ Φ =>
    obtain ⟨_, hl, hc⟩ := hok
    have hstd : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.RankinQ.isStd_local v
    have hχc := GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.continuous_charInv (GP.psiF v) hstd.1
    have hχ1 : (GP.psiF v)⁻¹ ≠ 1 := inv_ne_one.2 hstd.2.1
    have hf := (GlobalTheory.CompanionTheory.SplitPi.sPiRep (Qv v) (GP.psiF v)⁻¹ hχc hχ1 (cAt c v w₁) (cAt c v w₂)
      (GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.isUnit1_cAt c v w₁) (GlobalTheory.CompanionTheory.BaseChangeFunctionalEquation.isUnit1_cAt c v w₂) Φ ⟨hl, hc⟩ 1 g).2
    obtain ⟨B, hB⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
    refine ⟨B, fun x => ?_⟩
    unfold fL
    rw [norm_mul, GlobalTheory.CompanionTheory.CtMeas.norm_ct, one_mul]
    change ‖GL2LocalData.piS (GP.psiF v)⁻¹ (cAt c v w₁) g (fun y => Φ (y * ((x : Qv v), ((x⁻¹ : (Qv v)ˣ) : Qv v))))
      (dg1 v w₁ ξ, dg1 v w₂ ξ)‖ ≤ B
    rw [GlobalTheory.T.split_weil_action_torus_equivariant (Qv v) (GP.psiF v)⁻¹ hχc hχ1 (cAt c v w₁) g Φ x]
    exact hB _
  | @ns w h σ η Φ =>
    refine ⟨‖(LM.ns w σ η Φ : LM c v).val g ξ‖, fun x => ?_⟩
    unfold fL
    rw [norm_mul, GlobalTheory.CompanionTheory.CtMeas.norm_ct, one_mul]
    exact le_rfl
end GlobalTheory.CompanionTheory.FexBound
