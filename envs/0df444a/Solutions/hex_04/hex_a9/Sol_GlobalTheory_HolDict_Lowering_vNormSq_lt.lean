-- Prove2me | solution 1 for GlobalTheory.HolDict.Lowering.vNormSq_lt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:46:30.674161+00:00
-- url     : https://prove2.me/submissions/0340a89a-f2a8-45e4-8422-d4a789722ddd

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Theorems.hex_8e.hex_27.Thm_GlobalTheory_HolDict_Lowering_cone_nonneg
import Theorems.hex_20.hex_58.Thm_GlobalTheory_HolDict_Lowering_rhoC_anti
import Theorems.hex_54.hex_d8.Thm_GlobalTheory_HolDict_Lowering_sum_root_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}
theorem solution (p : ℕ) (ε : Fin n → Bool) (hε : ∀ a, ε a = decide ((a : ℕ) < p)) (Λ μ : Fin n → ℝ)
    (hΛ : ∀ i j, i < j → ε i = ε j → Λ j ≤ Λ i) (hμ : ∀ i j, i < j → ε i = ε j → μ j ≤ μ i)
    (hV : ∀ a c : Fin n, ε a = true → ε c = false → vNormSq ε (Λ - root a c) < vNormSq ε Λ)
    (a c : Fin n) (ha : ε a = true) (hc : ε c = false) (hd : CDom ε (μ + root a c) Λ) :
    vNormSq ε μ < vNormSq ε Λ := by
  obtain ⟨co, hco, hd⟩ := hd
  have hap : (a : ℕ) < p := by simpa [hε a] using ha
  have hcp : p ≤ (c : ℕ) := by simpa [hε c] using hc
  let a0 : Fin n := ⟨p - 1, by have := c.2; omega⟩
  let c0 : Fin n := ⟨p, by have := c.2; omega⟩
  have ha0v : (a0 : ℕ) = p - 1 := rfl
  have hc0v : (c0 : ℕ) = p := rfl
  have ha0 : ε a0 = true := by rw [hε]; simp only [decide_eq_true_eq]; omega
  have hc0 : ε c0 = false := by rw [hε]; simp only [decide_eq_false_iff_not]; omega
  set L : Fin n → ℝ := Λ + (2 : ℝ) • rhoC ε with hL
  set M : Fin n → ℝ := μ + (2 : ℝ) • rhoC ε with hM
  set γ : Fin n → ℝ := ∑ i, ∑ j, (co i j : ℝ) • root i j with hγ
  have hδ : ∀ k, L k - M k = root a c k + γ k := by
    intro k
    have := congrFun hd k
    simp only [hL, hM, Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  have hN : ∀ i j, i < j → ε i = ε j → (L + M) j ≤ (L + M) i := by
    intro i j hij h
    have := hΛ i j hij h
    have := hμ i j hij h
    have := rhoC_anti ε i j hij h
    simp only [hL, hM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hgap : 1 < L a0 - L c0 := by
    have h1 := hV a0 c0 ha0 hc0
    have hne : a0 ≠ c0 := fun h => by rw [h, hc0] at ha0; exact absurd ha0 (by simp)
    have h2 : vNormSq ε (Λ - root a0 c0) = vNormSq ε Λ - 2 * ∑ i, root a0 c0 i * L i
        + ∑ i, root a0 c0 i * root a0 c0 i := by
      simp only [vNormSq, nsq, dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hL, Pi.add_apply, Pi.sub_apply]
      ring
    rw [sum_root_mul, sum_root_mul] at h2
    have h3 : root a0 c0 a0 - root a0 c0 c0 = 2 := by
      simp [root, Pi.single_apply, hne, hne.symm]; norm_num
    linarith
  have h1 : vNormSq ε Λ - vNormSq ε μ = ∑ k, root a c k * (L + M) k + ∑ k, γ k * (L + M) k := by
    simp only [vNormSq, nsq, dot, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hL, ← hM, ← add_mul, ← hδ, Pi.add_apply]
    ring
  rw [sum_root_mul] at h1
  have h2 := cone_nonneg ε co hco _ hN
  have h3 : (L + M) a0 ≤ (L + M) a := by
    rcases eq_or_lt_of_le (show a ≤ a0 by rw [Fin.le_def]; omega) with h | h
    · rw [h]
    · exact hN _ _ h (ha.trans ha0.symm)
  have h4 : (L + M) c ≤ (L + M) c0 := by
    rcases eq_or_lt_of_le (show c0 ≤ c by rw [Fin.le_def]; omega) with h | h
    · rw [h]
    · exact hN _ _ h (hc0.trans hc.symm)
  have h5 : γ c0 - γ a0 ≥ 0 := by
    have := cone_nonneg ε co hco (fun k => root c0 a0 k) (by
      intro i j hij h
      have hi : i ≠ a0 := by
        rintro rfl
        have : ε j = true := h.symm.trans ha0
        rw [hε] at this
        simp only [decide_eq_true_eq] at this
        rw [Fin.lt_def] at hij
        omega
      have hj : j ≠ c0 := by
        rintro rfl
        have : ε i = false := h.trans hc0
        rw [hε] at this
        simp only [decide_eq_false_iff_not] at this
        rw [Fin.lt_def] at hij
        omega
      simp only [root, Pi.sub_apply, Pi.single_apply, if_neg hi, if_neg hj]
      split_ifs <;> norm_num)
    simp only [mul_comm _ (root c0 a0 _)] at this
    rw [sum_root_mul] at this
    exact this
  have h6 : root a c a0 ≤ 1 := by
    simp only [root, Pi.sub_apply, Pi.single_apply]; split_ifs <;> norm_num
  have h7 : -1 ≤ root a c c0 := by
    simp only [root, Pi.sub_apply, Pi.single_apply]; split_ifs <;> norm_num
  have h8 := hδ a0
  have h9 := hδ c0
  simp only [Pi.add_apply] at h1 h2 h3 h4 ⊢
  linarith
