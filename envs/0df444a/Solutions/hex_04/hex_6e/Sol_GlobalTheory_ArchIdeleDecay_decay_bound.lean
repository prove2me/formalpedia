-- Prove2me | solution 1 for GlobalTheory.ArchIdeleDecay.decay_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:28:28.411076+00:00
-- url     : https://prove2.me/submissions/2e68f567-c5a1-4e45-8766-6c2ef91cff11

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleWithArchimedeanComponents
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableIdelesPowerDecay
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchIdeleDecay
open MeasureTheory Measure Set
open scoped ENNReal
attribute [local instance] secondCountable_unitsC borel_unitsC
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.ArchIdeleDecay
theorem _root_.solution (k : ℕ) (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    (∏ i, (x i ^ 2)⁻¹) * ((∏ i, x i ^ 2) ^ (k + 1) / (1 + ∑ i, x i) ^ ((2 * k + 3) * Fintype.card ι)) ≤
      ∏ i, (1 + x i) ^ (-(3 : ℝ)) := by
  set S := 1 + ∑ i, x i with hSdef
  have hS : ∀ i, 1 + x i ≤ S := fun i => by
    have := Finset.single_le_sum (f := x) (fun j _ => (hx j).le) (Finset.mem_univ i)
    linarith
  have hpos : ∀ i, 0 < 1 + x i := fun i => by linarith [hx i]
  have hS0 : 0 < S := by
    have : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).le
    linarith
  rw [← Finset.prod_pow, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by have := hx i; positivity) fun i _ => ?_
  have hxi := hx i
  have hxS : x i ≤ S := by linarith [hS i]
  have e1 : (x i ^ 2)⁻¹ * ((x i ^ 2) ^ (k + 1) / S ^ (2 * k + 3)) = (x i ^ 2) ^ k / S ^ (2 * k + 3) := by
    have hx2 : x i ^ 2 ≠ 0 := by positivity
    rw [pow_succ' (x i ^ 2) k, ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hx2, one_mul]
  have e2 : (1 + x i) ^ (-(3 : ℝ)) = ((1 + x i) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (hpos i).le]; norm_cast
  rw [e1, e2]
  calc (x i ^ 2) ^ k / S ^ (2 * k + 3) ≤ (S ^ 2) ^ k / S ^ (2 * k + 3) := by gcongr
    _ = (S ^ 3)⁻¹ := by rw [← pow_mul, pow_add]; field_simp
    _ ≤ ((1 + x i) ^ 3)⁻¹ := by have := hpos i; gcongr; exact hS i
end GlobalTheory.ArchIdeleDecay
