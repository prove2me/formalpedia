-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.sl_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:00.542484+00:00
-- url     : https://prove2.me/submissions/c07956f1-91e0-45d5-b45b-ebd241044556

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_12.hex_35.Thm_GlobalTheory_ThK_Dbl_sch_eq
import Theorems.hex_03.hex_ad.Thm_GlobalTheory_ThK_Dbl_sl_coset
import Theorems.hex_23.hex_5b.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_add
import Theorems.hex_c8.hex_41.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_smul
import Theorems.hex_af.hex_fb.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_zero
import Theorems.hex_10.hex_eb.Thm_GroundTheory_Automorphic_GJMatrix_integrable_of_mem_schwartzBruhatPi
import Theorems.hex_5e.hex_f8.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatPi_eq_cosetSpanPi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global
theorem solution {Φ : (κ ⊕ κ → AF F) → ℂ} (h : Φ ∈ schA F (κ ⊕ κ)) : (∀ a, sl a Φ ∈ schwartzBruhatPi F κ) ∧
    Summable fun ξ : κ ⊕ κ → F => adelicFourierPi F (sl (rt (ξ ∘ .inl)) Φ) (rt (ξ ∘ .inr)) := by
  rw [sch_eq, schwartzBruhatPi_eq_cosetSpanPi] at h
  induction h using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨f, J, b, rfl⟩ := hG
    exact sl_coset f J b
  | zero =>
    refine ⟨fun a => zero_mem _, summable_zero.congr fun ξ => ?_⟩
    exact (congrFun adelicFourierPi_zero _).symm
  | add G H _ _ hG hH =>
    refine ⟨fun a => add_mem (hG.1 a) (hH.1 a), (hG.2.add hH.2).congr fun ξ => ?_⟩
    exact (congrFun (adelicFourierPi_add (integrable_of_mem_schwartzBruhatPi (hG.1 _))
      (integrable_of_mem_schwartzBruhatPi (hH.1 _))) _).symm
  | smul c G _ hG =>
    refine ⟨fun a => Submodule.smul_mem _ c (hG.1 a), (hG.2.mul_left c).congr fun ξ => ?_⟩
    exact (congrFun (adelicFourierPi_smul c (sl (rt (ξ ∘ .inl)) G)) _).symm
