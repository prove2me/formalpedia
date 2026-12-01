-- Prove2me | solution 1 for VehShare.SeqBounds.Bseq_antitone_workload
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:36:50.478827+00:00
-- url     : https://prove2.me/submissions/4b56f64c-4cbe-4a69-8d49-859068ba0227

import Definitions.hex_d4.hex_40.Def_VehShare_SeqBounds_Bseq
import Definitions.hex_04.hex_36.Def_VehShare_SeqBounds_IsFeasible2
import Definitions.hex_61.hex_10.Def_VehShare_SeqBounds_LamOverMu
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Matrix
namespace VehShare.SeqBounds

/-- **`B^K_i(q^s) ≥ B^K_i`: the bounds decrease in the workload.**
Benjaafar, Shen, *Pricing in On-Demand (and One-Way) Vehicle Sharing Networks*, SSRN 3998297
(version of 2023-01-10), proof of Theorem 2, p. 10 (unnumbered display: "By substituting `q^s_ij` for all
`(i,j)` in `𝒜` with their largest values 1 and using the notation `B^K_i = B^K_i(𝟏)` ... Hence,
`α(K) ≥ B^K_i(q^s) ≥ B^K_i` for all `i = 1, 2, ···, K`").

Let `N ≥ 1` and let `q^s` be feasible for Problem (2). Then
1. for all workloads `0 ≤ W ≤ W'` and all indices `j, i`, `Bseq N W' j i ≤ Bseq N W j i`;
2. `0 ≤ λ/μ ≤ Λ/μ`, where `λ/μ` is the workload of `q^s`;
3. for all `j, i`, `B^j_i = Bseq N (Λ/μ) j i ≤ Bseq N (λ/μ) j i = B^j_i(q^s)`.

**Formalization Note.** Clauses 1 and 3 hold for all indices, not only the paper's `1 ≤ i ≤ K`
(a generalization; Reading 9). Only feasibility of `q^s` is used, with any `Δ`. -/
theorem _root_.solution (P : Instance) (Δ : ℝ) (qs : P.L → P.L → ℝ)
    (hqs : IsFeasible2 P Δ qs) (N : ℕ) (hN : 1 ≤ N) :
    (∀ W W' : ℝ, 0 ≤ W → W ≤ W' → ∀ j i : ℕ, Bseq N W' j i ≤ Bseq N W j i) ∧
      (0 ≤ workload P qs ∧ workload P qs ≤ LamOverMu P) ∧
      ∀ j i : ℕ, Bseq N (LamOverMu P) j i ≤ Bseq N (workload P qs) j i := by
  classical
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have b0 (W : ℝ) (j : ℕ) : Bseq N W j 0 = 0 := Bseq.eq_1 _ _ _
  have bs (W : ℝ) (j i : ℕ) : Bseq N W j (i+1) =
      (j:ℝ) / ((N:ℝ)+(j:ℝ)-1+W*(1-Bseq N W (j-1) i)) := Bseq.eq_2 _ _ _ _
  have bounded (W : ℝ) (hW : 0 ≤ W) (i j : ℕ) : Bseq N W j i ≤ 1 := by
    induction i generalizing j with
    | zero => rw [b0]; norm_num
    | succ i ih =>
      rw [bs]
      by_cases hj : j=0
      · simp [hj]
      · have hj' : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
        have hw : 0 ≤ W*(1-Bseq N W (j-1) i) := mul_nonneg hW (sub_nonneg.mpr (ih _))
        exact (div_le_iff₀ (by linarith)).2 (by linarith)
  have ant (W W' : ℝ) (hW : 0 ≤ W) (hWW : W ≤ W') (j i : ℕ) :
      Bseq N W' j i ≤ Bseq N W j i := by
    induction i generalizing j with
    | zero => rw [b0,b0]
    | succ i ih =>
      rw [bs,bs]
      by_cases hj : j=0
      · simp [hj]
      · have hj' : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
        have ha : 0 ≤ 1 - Bseq N W (j-1) i := sub_nonneg.mpr (bounded W hW i _)
        have hw : 0 ≤ W*(1-Bseq N W (j-1) i) := mul_nonneg hW ha
        have hh := mul_le_mul hWW (sub_le_sub_left (ih (j-1)) 1) ha (hW.trans hWW)
        exact div_le_div_of_nonneg_left hj'.le (by linarith) (by linarith only [hh])
  have ht (i j : P.L) : 0 ≤ meanTime P i j := by
    let A := -subGen P i j
    let x := A⁻¹ *ᵥ (fun _ => (1:ℝ))
    have hx (s : P.Ph i j) : 0 ≤ x s := by
      by_cases hA : IsUnit A.det
      · by_contra! h
        have hne : (Finset.univ : Finset (P.Ph i j)).Nonempty := ⟨s,Finset.mem_univ _⟩
        obtain ⟨p,hp,hmin⟩ := Finset.univ.exists_min_image x hne
        have hneg : x p < 0 := (hmin s (Finset.mem_univ _)).trans_lt h
        have hsolve : A *ᵥ x = fun _ => (1:ℝ) := by
          rw [show x = A⁻¹ *ᵥ (fun _ => (1:ℝ)) from rfl,Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]
        have hrow : ∑ t, A p t = P.e i j p := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
          have hother : ∑ t ∈ Finset.univ.erase p, A p t =
              -∑ t ∈ Finset.univ.erase p, P.r i j p t := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro t ht
            simp [A,subGen,Ne.symm (Finset.ne_of_mem_erase ht)]
          rw [hother]
          simp [A,subGen] <;> ring
        have hh : (A *ᵥ x) p ≤ 0 := calc
          _ = ∑ t, A p t * x t := rfl
          _ ≤ ∑ t, A p t * x p := by
            apply Finset.sum_le_sum
            intro t ht
            by_cases hc : p=t
            · simp [hc]
            · have hAn : A p t ≤ 0 := by
                simpa [A,subGen,hc] using P.r_nonneg i j p t
              exact mul_le_mul_of_nonpos_left (hmin t ht) hAn
          _ = P.e i j p * x p := by rw [← Finset.sum_mul,hrow]
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (P.e_nonneg i j p) hneg.le
        rw [hsolve] at hh
        norm_num at hh
      · rw [show x = A⁻¹ *ᵥ (fun _ => (1:ℝ)) from rfl,Matrix.nonsing_inv_apply_not_isUnit A hA,Matrix.zero_mulVec]
        exact le_rfl
    change 0 ≤ dotProduct (P.β i j) x
    exact Finset.sum_nonneg fun s _ => mul_nonneg (P.β_nonneg i j s) (hx s)
  have hw : 0 ≤ workload P qs := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (P.Λ_nonneg i j) (hqs.1 i j).1) (ht i j)
  have hw' : workload P qs ≤ LamOverMu P :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (calc
        P.Λ i j * qs i j ≤ P.Λ i j * 1 := mul_le_mul_of_nonneg_left (hqs.1 i j).2 (P.Λ_nonneg i j)
        _ = P.Λ i j := mul_one _) (ht i j)
  exact ⟨ant,⟨hw,hw'⟩,ant _ _ hw hw'⟩


end VehShare.SeqBounds
