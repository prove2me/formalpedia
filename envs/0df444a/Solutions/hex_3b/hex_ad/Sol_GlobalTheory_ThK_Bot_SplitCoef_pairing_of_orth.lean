-- Prove2me | solution 1 for GlobalTheory.ThK.Bot.SplitCoef.pairing_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:47:50.995856+00:00
-- url     : https://prove2.me/submissions/2a39b1cc-a5e0-49e6-b37a-265c03d64df9

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocalStatement
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGLStatement
import Definitions.hex_49.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingIntegralUnramifiedStatement
import Definitions.hex_d4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupportStatement
import Definitions.hex_48.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumLatticeIndicatorStatement
import Definitions.hex_0d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingZetaValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.SplitCoef
theorem _root_.solution {α : Type} [MeasurableSpace α] {m : Measure α} {f p h : α → ℂ} (hf : MemLp f 2 m) (hp : MemLp p 2 m)
    (hh : MemLp h 2 m) (a a' : ℂ) (h1 : ∫ x, (f x - a * p x) * starRingEnd ℂ (h x) ∂m = 0)
    (h2 : ∫ x, p x * starRingEnd ℂ (h x - a' * p x) ∂m = 0) :
    ∫ x, f x * starRingEnd ℂ (h x) ∂m = a * starRingEnd ℂ a' * ∫ x, p x * starRingEnd ℂ (p x) ∂m := by
  have hhs : MemLp (fun x => starRingEnd ℂ (h x)) 2 m := hh.star
  have hps : MemLp (fun x => starRingEnd ℂ (p x)) 2 m := hp.star
  have i1 : Integrable (fun x => f x * starRingEnd ℂ (h x)) m := hf.integrable_mul hhs
  have i2 : Integrable (fun x => p x * starRingEnd ℂ (h x)) m := hp.integrable_mul hhs
  have i3 : Integrable (fun x => p x * starRingEnd ℂ (p x)) m := hp.integrable_mul hps
  have e1 : ∫ x, f x * starRingEnd ℂ (h x) ∂m = a * ∫ x, p x * starRingEnd ℂ (h x) ∂m := by
    have : (fun x => (f x - a * p x) * starRingEnd ℂ (h x))
        = fun x => f x * starRingEnd ℂ (h x) - a * (p x * starRingEnd ℂ (h x)) := by
      funext x; ring
    rw [this, integral_sub i1 (i2.const_mul a), integral_const_mul] at h1
    exact sub_eq_zero.mp h1
  have e2 : ∫ x, p x * starRingEnd ℂ (h x) ∂m = starRingEnd ℂ a' * ∫ x, p x * starRingEnd ℂ (p x) ∂m := by
    have : (fun x => p x * starRingEnd ℂ (h x - a' * p x))
        = fun x => p x * starRingEnd ℂ (h x) - starRingEnd ℂ a' * (p x * starRingEnd ℂ (p x)) := by
      funext x; simp only [map_sub, map_mul]; ring
    rw [this, integral_sub i2 (i3.const_mul _), integral_const_mul] at h2
    exact sub_eq_zero.mp h2
  rw [e1, e2, mul_assoc]
