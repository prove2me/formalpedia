-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:05:41.641514+00:00
-- url     : https://prove2.me/submissions/b67a29dc-55ce-4253-a7db-625fcb52fba2

import Mathlib
import Definitions.hex_14.hex_24.Def_SinkhornHall_Model
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis
import Definitions.hex_b8.hex_23.Def_SinkhornHall_Supplement_KL

open Finset Filter Topology

open SinkhornHall
open SinkhornHall.Supplement

/-- **Lemma 4.5.**
Hayashi–Hirai–Sakabe, arXiv:2204.07425v2, Lemma 4.5, p.17: "D(N*‖M_0) ≤ 2n log nA_max/A_min."

Setting of §4 (p.15): `A` is a nonnegative `n × n` matrix with no zero row or column (no isolated
node of `G = G(A)`), `(r, c) = (1, 1)`, `A_max` its largest entry and `A_min` its least positive
entry; `M_0 = R(C(A))` and `N*` is the limit of the Sinkhorn sequence (2.6).

**Formalization Note.** `N*` enters as a hypothesis `N_k → N*` (Theorem 2.10). `D` is `matKL` in
`EReal`; `log` is `Real.log` (natural). -/
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∃ j, 0 < A i j) (hcol : ∀ j, ∃ i, 0 < A i j)
    (Nstar : Matrix (Fin n) (Fin n) ℝ) (hN : Tendsto (sinkhornN A 1 1) atTop (𝓝 Nstar)) :
    matKL Nstar (sinkhornM A 1 1 0) ≤
      ((2 * (n : ℝ) * Real.log ((n : ℝ) * SinkhornHall.Amax A / SinkhornHall.Amin A) : ℝ) :
        EReal) := by
          rcases Nat.eq_zero_or_pos n with hn | hn
          · subst hn
            simp [matKL, SinkhornHall.klDiv]
          have i0 : Fin n := ⟨0, hn⟩
          -- column normalization properties
          have hcolN : ∀ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, A i j = 0 → B i j = 0) →
              (∀ i j, 0 ≤ colNormMat 1 B i j) ∧ (∀ i j, A i j = 0 → colNormMat 1 B i j = 0) ∧
              (∀ j, ∑ i, colNormMat 1 B i j ≤ 1) := by
            intro B hB0 hBz
            refine ⟨?_, ?_, ?_⟩
            · intro i j
              simp only [colNormMat, Pi.one_apply]
              exact mul_nonneg (div_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hB0 i j)) (hB0 i j)
            · intro i j h
              simp [colNormMat, hBz i j h]
            · intro j
              simp only [colNormMat, Pi.one_apply]
              rw [← Finset.mul_sum]
              by_cases hS : ∑ i, B i j = 0
              · rw [hS]; simp
              · rw [div_mul_cancel₀ _ hS]
          have hrowN : ∀ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, A i j = 0 → B i j = 0) →
              (∀ i j, 0 ≤ rowNormMat 1 B i j) ∧ (∀ i j, A i j = 0 → rowNormMat 1 B i j = 0) := by
            intro B hB0 hBz
            refine ⟨?_, ?_⟩
            · intro i j
              simp only [rowNormMat, Pi.one_apply]
              exact mul_nonneg (div_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hB0 i j)) (hB0 i j)
            · intro i j h
              simp [rowNormMat, hBz i j h]
          have hinv : ∀ k, (∀ i j, 0 ≤ sinkhornN A 1 1 k i j) ∧
              (∀ i j, A i j = 0 → sinkhornN A 1 1 k i j = 0) ∧
              (∀ j, ∑ i, sinkhornN A 1 1 k i j ≤ 1) := by
            intro k
            induction k with
            | zero => exact hcolN A hA (fun i j h => h)
            | succ k ih =>
              obtain ⟨h1, h2, _⟩ := ih
              obtain ⟨h3, h4⟩ := hrowN _ h1 h2
              exact hcolN _ h3 h4
          -- limit properties
          have hlim : ∀ i j, Tendsto (fun k => sinkhornN A 1 1 k i j) atTop (𝓝 (Nstar i j)) :=
            fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hN i) j
          have hS0 : ∀ i j, 0 ≤ Nstar i j := fun i j =>
            ge_of_tendsto' (hlim i j) (fun k => (hinv k).1 i j)
          have hSz : ∀ i j, A i j = 0 → Nstar i j = 0 := fun i j h =>
            tendsto_nhds_unique (hlim i j) (by
              simp only [(hinv _).2.1 i j h]; exact tendsto_const_nhds)
          have hScol : ∀ j, ∑ i, Nstar i j ≤ 1 := fun j =>
            le_of_tendsto' (tendsto_finsetSum _ fun i _ => hlim i j) (fun k => (hinv k).2.2 j)
          have hS1 : ∀ i j, Nstar i j ≤ 1 := fun i j =>
            le_trans (Finset.single_le_sum (fun i _ => hS0 i j) (Finset.mem_univ i)) (hScol j)
          -- Amin, Amax
          have hfin : Set.Finite {a : ℝ | ∃ i j, A i j = a} :=
            (Set.finite_range (fun p : Fin n × Fin n => A p.1 p.2)).subset
              (by rintro a ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩)
          have hAmax : ∀ i j, A i j ≤ SinkhornHall.Amax A := fun i j =>
            le_csSup hfin.bddAbove ⟨i, j, rfl⟩
          have hAmin : ∀ i j, 0 < A i j → SinkhornHall.Amin A ≤ A i j := fun i j h =>
            csInf_le ⟨0, by rintro a ⟨i, j, h, rfl⟩; exact h.le⟩ ⟨i, j, h, rfl⟩
          have hAminpos : 0 < SinkhornHall.Amin A := by
            have hne : Set.Nonempty {a : ℝ | ∃ i j, 0 < A i j ∧ A i j = a} := by
              obtain ⟨j, hj⟩ := hrow i0
              exact ⟨_, i0, j, hj, rfl⟩
            have hf2 : Set.Finite {a : ℝ | ∃ i j, 0 < A i j ∧ A i j = a} :=
              hfin.subset (by rintro a ⟨i, j, _, rfl⟩; exact ⟨i, j, rfl⟩)
            obtain ⟨i, j, h, he⟩ := hne.csInf_mem hf2
            unfold SinkhornHall.Amin
            rw [← he]; exact h
          set amin := SinkhornHall.Amin A with hamin
          set amax := SinkhornHall.Amax A with hamax
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          have hamaxpos : 0 < amax := by
            obtain ⟨j, hj⟩ := hrow i0
            exact lt_of_lt_of_le hj (hAmax i0 j)
          set t := amin / (n * amax) with ht
          have htpos : 0 < t := by positivity
          have htn : t ≤ 1 / n := by
            obtain ⟨j, hj⟩ := hrow i0
            rw [ht, div_le_div_iff₀ (by positivity) hnpos]
            nlinarith [hAmin i0 j hj, hAmax i0 j]
          have ht1 : t ≤ 1 := le_trans htn (by rw [div_le_one hnpos]; exact_mod_cast hn)
          -- lower bound on M0
          have hN0 := hinv 0
          have hM0 : ∀ i j, 0 < A i j → t * t ≤ sinkhornM A 1 1 0 i j := by
            intro i j hij
            have hSj : ∑ i', A i' j ≤ n * amax := by
              calc ∑ i', A i' j ≤ ∑ _i' : Fin n, amax := Finset.sum_le_sum fun i' _ => hAmax i' j
                _ = n * amax := by simp
            have hSjpos : 0 < ∑ i', A i' j :=
              lt_of_lt_of_le hij (Finset.single_le_sum (fun i _ => hA i j) (Finset.mem_univ i))
            have hN0ij : t ≤ sinkhornN A 1 1 0 i j := by
              show t ≤ colNormMat 1 A i j
              simp only [colNormMat, Pi.one_apply]
              rw [one_div_mul_eq_div, ht]
              exact div_le_div₀ hij.le (hAmin i j hij) hSjpos hSj
            have hR : ∑ j', sinkhornN A 1 1 0 i j' ≤ n := by
              calc ∑ j', sinkhornN A 1 1 0 i j' ≤ ∑ _j' : Fin n, (1:ℝ) := Finset.sum_le_sum fun j' _ =>
                    le_trans (Finset.single_le_sum (fun i _ => hN0.1 i j') (Finset.mem_univ i)) (hN0.2.2 j')
                _ = n := by simp
            have hRpos : 0 < ∑ j', sinkhornN A 1 1 0 i j' :=
              lt_of_lt_of_le (lt_of_lt_of_le htpos hN0ij)
                (Finset.single_le_sum (fun j _ => hN0.1 i j) (Finset.mem_univ j))
            show t * t ≤ rowNormMat 1 (sinkhornN A 1 1 0) i j
            simp only [rowNormMat, Pi.one_apply]
            rw [one_div_mul_eq_div]
            calc t * t ≤ t / n := by
                  rw [le_div_iff₀ hnpos]
                  have := mul_le_mul_of_nonneg_left htn htpos.le
                  rw [mul_one_div] at this
                  calc t * t * n = (t * n) * t := by ring
                    _ ≤ 1 * t := by
                      apply mul_le_mul_of_nonneg_right _ htpos.le
                      rw [le_div_iff₀ hnpos] at htn; linarith
                    _ = t := one_mul t
              _ ≤ sinkhornN A 1 1 0 i j / ∑ j', sinkhornN A 1 1 0 i j' :=
                  div_le_div₀ (hN0.1 i j) hN0ij hRpos hR
          have hlog : Real.log (n * amax / amin) = - Real.log t := by
            rw [← Real.log_inv, ht, inv_div]
          have hlt : Real.log t ≤ 0 := Real.log_nonpos htpos.le ht1
          rw [hlog]
          unfold matKL SinkhornHall.klDiv
          rw [if_neg]
          swap
          · rintro ⟨p, hp0, hpp⟩
            simp only at hp0 hpp
            have hAp : 0 < A p.1 p.2 := by
              rcases (hA p.1 p.2).lt_or_eq with h | h
              · exact h
              · exact absurd (hSz p.1 p.2 h.symm) hpp.ne'
            have := hM0 p.1 p.2 hAp
            rw [hp0] at this
            nlinarith
          rw [EReal.coe_le_coe_iff]
          have hterm : ∀ p : Fin n × Fin n, Nstar p.1 p.2 * Real.log (Nstar p.1 p.2 / sinkhornM A 1 1 0 p.1 p.2)
              ≤ Nstar p.1 p.2 * (-2 * Real.log t) := by
            intro p
            rcases (hS0 p.1 p.2).lt_or_eq with h | h
            · have hAp : 0 < A p.1 p.2 := by
                rcases (hA p.1 p.2).lt_or_eq with h' | h'
                · exact h'
                · exact absurd (hSz p.1 p.2 h'.symm) h.ne'
              have hm := hM0 p.1 p.2 hAp
              have hmpos : 0 < sinkhornM A 1 1 0 p.1 p.2 := lt_of_lt_of_le (by positivity) hm
              apply mul_le_mul_of_nonneg_left _ h.le
              rw [Real.log_div h.ne' hmpos.ne']
              have h1 : Real.log (Nstar p.1 p.2) ≤ 0 := Real.log_nonpos h.le (hS1 _ _)
              have h2 : Real.log (t * t) ≤ Real.log (sinkhornM A 1 1 0 p.1 p.2) :=
                Real.log_le_log (by positivity) hm
              rw [Real.log_mul htpos.ne' htpos.ne'] at h2
              linarith
            · rw [← h]; simp
          calc ∑ p : Fin n × Fin n, Nstar p.1 p.2 * Real.log (Nstar p.1 p.2 / sinkhornM A 1 1 0 p.1 p.2)
              ≤ ∑ p : Fin n × Fin n, Nstar p.1 p.2 * (-2 * Real.log t) := Finset.sum_le_sum fun p _ => hterm p
            _ = (∑ j, ∑ i, Nstar i j) * (-2 * Real.log t) := by
                rw [← Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
            _ ≤ (∑ _j : Fin n, (1:ℝ)) * (-2 * Real.log t) :=
                mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => hScol j) (by linarith)
            _ = 2 * n * -Real.log t := by simp; ring
