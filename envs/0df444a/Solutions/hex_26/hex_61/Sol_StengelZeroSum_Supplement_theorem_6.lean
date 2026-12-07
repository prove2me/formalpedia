-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:30:02.256575+00:00
-- url     : https://prove2.me/submissions/0724e098-fe5d-4ae9-8b3c-883f400badf2

import Mathlib
import Definitions.hex_0c.hex_88.Def_StengelZeroSum_Supplement_Gordan20
import Definitions.hex_91.hex_4b.Def_StengelZeroSum_Supplement_Tucker39

open Matrix

open StengelZeroSum
open StengelZeroSum.Supplement

/-- **Theorem 6**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Theorem 6, p.15: "Gordan's Theorem (20) proves Tucker's Theorem (39)."

Stated as an implication between the two theorems, each quantified over all real matrices of
positive dimensions: if Gordan's equivalence (20) holds for every `A ∈ ℝ^{m×n}` (all
`m, n ≥ 1`), then Tucker's Theorem (39) holds for every `A ∈ ℝ^{m×n}` (all `m, n ≥ 1`).

**Formalization Note** The hypothesis must range over all matrices, not only the conclusion's
`A`: the proof (pp.16–17) applies Gordan's Theorem to a different matrix `D` of size
`(m − k) × |J|` (both positive in the proof). Since both theorems are true, this implication is
also provable from Tucker's Theorem alone; the paper's contribution is the proof from Gordan's
Theorem. `Gordan20`, `Tucker39` are the definitions of (20), (39). -/
theorem solution :
    (∀ (m n : ℕ), 0 < m → 0 < n → ∀ A : Matrix (Fin m) (Fin n) ℝ, Gordan20 A) →
      ∀ (m n : ℕ), 0 < m → 0 < n → ∀ A : Matrix (Fin m) (Fin n) ℝ, Tucker39 A := by
        intro hG m n hm hn A
        classical
        let good : Fin n → Prop := fun j => ∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x = 0 ∧ 0 < x j
        have hxs : ∀ j, ∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x = 0 ∧ (good j → 1 ≤ x j) := by
          intro j
          by_cases h : good j
          · obtain ⟨x, hx0, hAx, hxj⟩ := h
            refine ⟨(1 / x j) • x, ?_, ?_, fun _ => ?_⟩
            · intro i
              have := hx0 i
              simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              exact mul_nonneg (div_nonneg zero_le_one hxj.le) this
            · rw [Matrix.mulVec_smul, hAx, smul_zero]
            · simp [hxj.ne']
          · exact ⟨0, le_refl _, by simp, fun h' => absurd h' h⟩
        choose xs hxs0 hxsA hxs1 using hxs
        set xstar : Fin n → ℝ := ∑ j, xs j with hxstar
        have hxstar0 : 0 ≤ xstar := Finset.sum_nonneg (fun j _ => hxs0 j)
        have hAxstar : A *ᵥ xstar = 0 := by rw [hxstar, Matrix.mulVec_sum]; simp [hxsA]
        have hxstar1 : ∀ j, good j → 1 ≤ xstar j := by
          intro j hj
          rw [hxstar, Finset.sum_apply]
          calc 1 ≤ xs j j := hxs1 j hj
            _ ≤ ∑ i, xs i j := Finset.single_le_sum (f := fun i => xs i j)
                (fun i _ => hxs0 i j) (Finset.mem_univ j)
        by_cases hall : ∀ j, good j
        · refine ⟨0, xstar, by simp, hxstar0, hAxstar, fun j => ?_⟩
          have := hxstar1 j (hall j)
          simp only [Matrix.zero_vecMul, Pi.zero_apply, add_zero]
          linarith
        push Not at hall
        obtain ⟨j0, hj0⟩ := hall
        let col : Fin n → (Fin m → ℝ) := fun j => fun r => A r j
        let g : Fin n → (Fin m → ℝ) := fun j => if good j then col j else 0
        let V : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range g)
        obtain ⟨q, hq⟩ := Submodule.exists_isCompl V
        let f : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := q.projection V hq.symm
        have hf : ∀ v, f v = 0 ↔ v ∈ V := fun v => Submodule.projection_apply_eq_zero_iff hq.symm
        let P : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' f
        have hPv : ∀ v, P *ᵥ v = f v := fun v => LinearMap.toMatrix'_mulVec f v
        have hPA : ∀ j, good j → ∀ r, (P * A) r j = 0 := by
          intro j hj r
          have h1 : P *ᵥ col j = 0 := by
            rw [hPv, hf]
            have : g j = col j := by simp [g, hj]
            rw [← this]
            exact Submodule.subset_span ⟨j, rfl⟩
          have h2 := congrFun h1 r
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, col] using h2
        let K := {j : Fin n // ¬ good j}
        let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
        have hk : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨⟨j0, hj0⟩⟩
        let D : Matrix (Fin m) (Fin (Fintype.card K)) ℝ := Matrix.of fun r i => (P * A) r (e i).1
        have hGD := hG m (Fintype.card K) hm hk D
        have hno : ¬ ∃ w : Fin (Fintype.card K) → ℝ, D *ᵥ w = 0 ∧ 0 ≤ w ∧ w ≠ 0 := by
          rintro ⟨w, hDw, hw0, hwne⟩
          obtain ⟨i0, hi0⟩ : ∃ i, w i ≠ 0 := by
            by_contra h
            push Not at h
            exact hwne (funext h)
          have hi0' : 0 < w i0 := lt_of_le_of_ne (hw0 i0) (Ne.symm hi0)
          let w' : Fin n → ℝ := fun j => if h : good j then 0 else w (e.symm ⟨j, h⟩)
          have hw'0 : 0 ≤ w' := by
            intro j
            by_cases h : good j
            · simp [w', h]
            · simp only [w', h, dif_neg, not_false_eq_true, Pi.zero_apply]
              exact hw0 _
          have hw'i0 : w' (e i0).1 = w i0 := by
            simp [w', (e i0).2]
          have hsum : ∀ F : Fin n → ℝ, ∑ j, F j * w' j = ∑ i, F (e i).1 * w i := by
            intro F
            rw [← Fintype.sum_subtype_add_sum_subtype good]
            have h1 : ∑ j : {j // good j}, F j * w' j = 0 := by
              apply Finset.sum_eq_zero
              intro j _
              simp [w', j.2]
            rw [h1, zero_add]
            rw [← e.sum_comp]
            apply Finset.sum_congr rfl
            intro i _
            simp [w', (e i).2]
          have hDw' : D *ᵥ w = P *ᵥ (A *ᵥ w') := by
            rw [Matrix.mulVec_mulVec]
            funext r
            simp only [Matrix.mulVec, dotProduct]
            rw [hsum (fun j => (P * A) r j)]
            rfl
          have hv : A *ᵥ w' ∈ V := by rw [← hf, ← hPv, ← hDw', hDw]
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
          let u : Fin n → ℝ := fun j => if good j then c j else 0
          have hAu : A *ᵥ u = A *ᵥ w' := by
            rw [← hc]
            funext r
            simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : good j
            · simp [u, g, col, h, mul_comm]
            · simp [u, g, h]
          let lam : ℝ := ∑ j, |c j|
          have hlam0 : 0 ≤ lam := Finset.sum_nonneg (fun j _ => abs_nonneg _)
          have hlamc : ∀ j, c j ≤ lam := fun j =>
            (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |c j|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ j))
          let x := lam • xstar - u + w'
          have hgood : good (e i0).1 := by
            refine ⟨x, ?_, ?_, ?_⟩
            · intro j
              simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              by_cases h : good j
              · have h1 := hxstar1 j h
                have h2 := hlamc j
                have h3 : u j = c j := by simp [u, h]
                have h4 : w' j = 0 := by simp [w', h]
                rw [h3, h4]
                nlinarith
              · have h3 : u j = 0 := by simp [u, h]
                have h4 := hw'0 j
                have h5 := hxstar0 j
                rw [h3]
                have : 0 ≤ lam * xstar j := mul_nonneg hlam0 h5
                simp only [Pi.zero_apply] at h4
                linarith
            · simp only [x]
              rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hAxstar, hAu]
              simp
            · simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              have h3 : u (e i0).1 = 0 := by simp [u, (e i0).2]
              rw [h3, hw'i0]
              have : 0 ≤ lam * xstar (e i0).1 := mul_nonneg hlam0 (hxstar0 _)
              linarith
          exact (e i0).2 hgood
        obtain ⟨z, hz⟩ := hGD.mp hno
        have hyA : ∀ j, (z ᵥ* P ᵥ* A) j = if h : good j then 0 else (z ᵥ* D) (e.symm ⟨j, h⟩) := by
          intro j
          rw [Matrix.vecMul_vecMul]
          by_cases h : good j
          · rw [dif_pos h]
            simp only [Matrix.vecMul, dotProduct]
            apply Finset.sum_eq_zero
            intro r _
            rw [hPA j h r, mul_zero]
          · rw [dif_neg h]
            simp only [Matrix.vecMul, dotProduct, D, Matrix.of_apply, Equiv.apply_symm_apply]
        refine ⟨z ᵥ* P, xstar, ?_, hxstar0, hAxstar, ?_⟩
        · intro j
          rw [hyA]
          split_ifs with h
          · exact le_refl _
          · exact (hz _).le
        · intro j
          rw [hyA]
          split_ifs with h
          · have := hxstar1 j h; linarith
          · have := hz (e.symm ⟨j, h⟩); have := hxstar0 j; simp only [Pi.zero_apply] at this; linarith
