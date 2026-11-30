-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_lintegral_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:52.213462+00:00
-- url     : https://prove2.me/submissions/c0cdc09c-b5e1-4209-820e-97321743a09b

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_a9.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_exists_blockChar
import Theorems.hex_a4.hex_72.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_coeffIntegrand
import Theorems.hex_b6.hex_ee.Thm_GroundTheory_Automorphic_GodementJacquet_coeffIntegrand_blockUnif_pow_mul
import Theorems.hex_b0.hex_5d.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_blockUnif_pow_inv_mul
import Theorems.hex_1e.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_measurableSet_blockOrds
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_bd.hex_8e.Thm_GroundTheory_Automorphic_GodementJacquet_exists_compact_of_coeff
import Theorems.hex_ee.hex_08.Thm_GroundTheory_Automorphic_GodementJacquet_norm_qs
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_01.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockSize_pos
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) [σ.IsIrreducible] (hc : IsCuspidal σ)
    (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ) (μ : Measure (levi F n β)) [μ.IsHaarMeasure] :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℂ, s₀ < s.re → ∀ (w : W) (ℓ : Module.Dual ℂ W),
      ℓ ∈ smoothVectors (Representation.dual σ) → ∀ k : Set.range β → ℤ,
        ∫⁻ m, {m : levi F n β | ∀ b, k b ≤ blockOrd F b m}.indicator
          (fun m => ‖coeffIntegrand σ θ w ℓ s m‖ₑ) m ∂μ < ⊤ := by
  classical
  obtain ⟨ω, hω⟩ := exists_blockChar (F := F) hσ
  set q : ℝ := (LocalField.residueCard F : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast LocalField.one_lt_residueCard (K := F)
  set A : ℝ := 1 + ∑ b, (θ (blockUnif F b) : ℝ) * ‖ω b‖ with hAdef
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => by positivity)
  have hs₀ : 0 ≤ Real.logb q A := Real.logb_nonneg hq hA
  refine ⟨Real.logb q A, hs₀, fun s hs w ℓ hℓ k => ?_⟩

  set c : Set.range β → ℂ := fun b => (θ (blockUnif F b) : ℂ) * ω b * qs F s ^ blockSize β b
    with hcdef
  have hqs : ‖qs F s‖ < A⁻¹ := by
    rw [norm_qs, ← hqdef]
    have h1 : q ^ (-s.re) < q ^ (-Real.logb q A) :=
      Real.rpow_lt_rpow_of_exponent_lt hq (neg_lt_neg hs)
    have h2 : q ^ (-Real.logb q A) = A⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_logb (by linarith) hq.ne' (by linarith)]
    exact h1.trans_eq h2
  have hqs1 : ‖qs F s‖ ≤ 1 := hqs.le.trans (inv_le_one_of_one_le₀ hA)
  have hc1 : ∀ b, ‖c b‖ < 1 := by
    intro b
    have hnb : 1 ≤ blockSize β b := blockSize_pos β b
    have hpow : ‖qs F s‖ ^ blockSize β b ≤ ‖qs F s‖ :=
      pow_le_of_le_one (norm_nonneg _) hqs1 (by omega)
    have hθω : (θ (blockUnif F b) : ℝ) * ‖ω b‖ ≤ A - 1 := by
      rw [hAdef, add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun b => (θ (blockUnif F b) : ℝ) * ‖ω b‖)
        (fun b _ => by positivity) (Finset.mem_univ b)
    simp only [hcdef, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      NNReal.abs_eq]
    have hApos : 0 < A := by linarith
    calc (θ (blockUnif F b) : ℝ) * ‖ω b‖ * ‖qs F s‖ ^ blockSize β b
        ≤ (θ (blockUnif F b) : ℝ) * ‖ω b‖ * ‖qs F s‖ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (A - 1) * A⁻¹ := mul_le_mul hθω hqs.le (norm_nonneg _) (by linarith)
      _ < 1 := by
          rw [sub_mul, mul_inv_cancel₀ hApos.ne']
          have : 0 < A⁻¹ := inv_pos.2 hApos
          linarith

  set g := coeffIntegrand σ θ w ℓ s with hgdef
  have hgc : Continuous g := continuous_coeffIntegrand hσ θ hθ w ℓ s
  have hgm : Measurable fun m => ‖g m‖ₑ := hgc.measurable.enorm
  let E : Finset (Set.range β) → Set (levi F n β) := fun S =>
    {m | (∀ b, k b ≤ blockOrd F b m) ∧ ∀ b ∉ S, blockOrd F b m < k b + blockSize β b}
  have hEm : ∀ S, MeasurableSet (E S) := fun S =>
    measurableSet_blockOrds (fun v => (∀ b, k b ≤ v b) ∧ ∀ b ∉ S, v b < k b + blockSize β b)
  have key : ∀ S, ∫⁻ m, (E S).indicator (fun m => ‖g m‖ₑ) m ∂μ < ⊤ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨C, hC, hmemC⟩ := exists_compact_of_coeff hσ hc w hℓ k
        (fun b => k b + blockSize β b)
      have hle : (E ∅).indicator (fun m => ‖g m‖ₑ) ≤ C.indicator fun m => ‖g m‖ₑ := by
        intro m
        by_cases hm : m ∈ E ∅
        · rw [Set.indicator_of_mem hm]
          by_cases hg : g m = 0
          · rw [hg, enorm_zero]
            exact zero_le
          · have hℓm : ℓ (σ m w) ≠ 0 := fun h => hg (by simp [hgdef, coeffIntegrand, h])
            rw [Set.indicator_of_mem (hmemC m hℓm fun b =>
              ⟨hm.1 b, (hm.2 b (Finset.notMem_empty b)).le⟩)]
        · rw [Set.indicator_of_notMem hm]
          exact zero_le
      refine (lintegral_mono hle).trans_lt ?_
      rw [lintegral_indicator hC.isClosed.measurableSet]
      have := setLIntegral_lt_top_of_isCompact (μ := μ) hC.measure_lt_top.ne hC
        (f := fun m => ‖g m‖₊) hgc.nnnorm
      simpa [enorm_eq_nnnorm] using this
    | insert b S hb ih =>
      have hρ : ‖c b‖ₑ < 1 := by
        rw [enorm_eq_nnnorm]
        exact_mod_cast (show ‖c b‖₊ < 1 from hc1 b)

      have hdec : ∀ m, (E (insert b S)).indicator (fun m => ‖g m‖ₑ) m =
          ∑' j : ℕ, {m : levi F n β | (blockUnif F b ^ j)⁻¹ * m ∈ E S}.indicator
            (fun m => ‖g m‖ₑ) m := by
        intro m
        have hnb : (0 : ℤ) < blockSize β b := by exact_mod_cast blockSize_pos β b
        have hmem : ∀ j : ℕ, (blockUnif F b ^ j)⁻¹ * m ∈ E S ↔
            (∀ b', b' ≠ b → k b' ≤ blockOrd F b' m) ∧
            (∀ b', b' ≠ b → b' ∉ S → blockOrd F b' m < k b' + blockSize β b') ∧
            k b ≤ blockOrd F b m - j * blockSize β b ∧
            blockOrd F b m - j * blockSize β b < k b + blockSize β b := by
          intro j
          simp only [E, Set.mem_ofPred_eq, blockOrd_blockUnif_pow_inv_mul]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun b' hb' => ?_, fun b' hb' hb'S => ?_, ?_, ?_⟩
            · simpa [hb'] using h1 b'
            · simpa [hb'] using h2 b' hb'S
            · simpa using h1 b
            · simpa using h2 b hb
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨fun b' => ?_, fun b' hb'S => ?_⟩
            · by_cases hb' : b' = b
              · subst hb'; simpa using h3
              · simpa [hb'] using h1 b' hb'
            · by_cases hb' : b' = b
              · subst hb'; simpa using h4
              · simpa [hb'] using h2 b' hb' hb'S
        have huniq : ∀ j j' : ℕ, (blockUnif F b ^ j)⁻¹ * m ∈ E S →
            (blockUnif F b ^ j')⁻¹ * m ∈ E S → j = j' := by
          intro j j' hj hj'
          obtain ⟨-, -, h3, h4⟩ := (hmem j).1 hj
          obtain ⟨-, -, h3', h4'⟩ := (hmem j').1 hj'
          have e1 : ((j : ℤ) - j' - 1) * blockSize β b < 0 := by nlinarith
          have e2 : ((j' : ℤ) - j - 1) * blockSize β b < 0 := by nlinarith
          have f1 : (j : ℤ) - j' - 1 < 0 := by
            by_contra h
            exact absurd e1 (not_lt.2 (mul_nonneg (not_lt.1 h) hnb.le))
          have f2 : (j' : ℤ) - j - 1 < 0 := by
            by_contra h
            exact absurd e2 (not_lt.2 (mul_nonneg (not_lt.1 h) hnb.le))
          omega
        by_cases hm : m ∈ E (insert b S)
        · rw [Set.indicator_of_mem hm]
          have hvb : k b ≤ blockOrd F b m := hm.1 b
          set d : ℤ := blockOrd F b m - k b with hd
          have hd0 : 0 ≤ d := by omega
          have hqd : 0 ≤ d / blockSize β b := Int.ediv_nonneg hd0 hnb.le
          have hmod := Int.emod_def d (blockSize β b)
          have hr0 := Int.emod_nonneg d hnb.ne'
          have hr1 := Int.emod_lt_of_pos d hnb
          set j₀ : ℕ := (d / blockSize β b).toNat with hj₀
          have hj₀' : ((j₀ : ℕ) : ℤ) = d / blockSize β b := Int.toNat_of_nonneg hqd
          have hP : (blockUnif F b ^ j₀)⁻¹ * m ∈ E S := by
            refine (hmem j₀).2 ⟨fun b' hb' => hm.1 b', fun b' hb' hb'S => hm.2 b' ?_, ?_, ?_⟩
            · simp [hb', hb'S]
            · rw [hj₀']; nlinarith
            · rw [hj₀']; nlinarith
          have hz : ∀ j ≠ j₀, {m : levi F n β | (blockUnif F b ^ j)⁻¹ * m ∈ E S}.indicator
              (fun m => ‖g m‖ₑ) m = 0 := fun j hj =>
            Set.indicator_of_notMem (s := {m : levi F n β | (blockUnif F b ^ j)⁻¹ * m ∈ E S})
              (fun h => hj (huniq j j₀ h hP)) _
          rw [tsum_eq_single j₀ hz, Set.indicator_of_mem
            (show m ∈ {m : levi F n β | (blockUnif F b ^ j₀)⁻¹ * m ∈ E S} from hP)]
        · rw [Set.indicator_of_notMem hm]
          symm
          refine ENNReal.tsum_eq_zero.2 fun j => Set.indicator_of_notMem
            (s := {m : levi F n β | (blockUnif F b ^ j)⁻¹ * m ∈ E S}) (fun h => hm ?_) _
          obtain ⟨h1, h2, h3, -⟩ := (hmem j).1 h
          refine ⟨fun b' => ?_, fun b' hb' => ?_⟩
          · by_cases hb' : b' = b
            · subst hb'
              have : (0 : ℤ) ≤ j * blockSize β b' := by positivity
              linarith
            · exact h1 b' hb'
          · exact h2 b' (fun e => hb' (e ▸ Finset.mem_insert_self _ _))
              (fun e => hb' (Finset.mem_insert_of_mem e))
      rw [lintegral_congr fun m => hdec m]
      rw [lintegral_tsum fun j => ((hgm.indicator (show MeasurableSet
        {m : levi F n β | (blockUnif F b ^ j)⁻¹ * m ∈ E S} from
          (hEm S).preimage (measurable_const_mul _))).aemeasurable)]
      have hterm : ∀ j : ℕ, ∫⁻ m, {m : levi F n β | (blockUnif F b ^ j)⁻¹ * m ∈ E S}.indicator
          (fun m => ‖g m‖ₑ) m ∂μ = ‖c b‖ₑ ^ j * ∫⁻ m, (E S).indicator (fun m => ‖g m‖ₑ) m ∂μ := by
        intro j
        rw [← lintegral_mul_left_eq_self _ (blockUnif F b ^ j), ← lintegral_const_mul _
          ((hgm.indicator (hEm S)))]
        refine lintegral_congr fun m => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq, inv_mul_cancel_left]
        split_ifs
        · rw [hgdef, coeffIntegrand_blockUnif_pow_mul hω, enorm_mul, enorm_pow]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hρ)) ih
  have h := key Finset.univ
  have hEu : E Finset.univ = {m : levi F n β | ∀ b, k b ≤ blockOrd F b m} := by
    ext m
    simp [E]
  rwa [hEu] at h
end GroundTheory.Automorphic.GodementJacquet
