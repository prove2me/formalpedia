-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:29:22.816178+00:00
-- url     : https://prove2.me/submissions/3cae3dcc-a1d2-47b3-a0da-4a10dc48fecc

import Mathlib
import Definitions.hex_d8.hex_2a.Def_ZeroSumLP_DantzigExt_MatrixGame

open Matrix ZeroSumLP.DantzigExt

namespace StengelZeroSum.Supplement

/-- **Theorem 2 (The minimax theorem)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Theorem 2, p.6:
"Consider optimal `x, v` for (7) and `y, u` for (8). Then `u = v` (the value of the game),
`x` is a min-max strategy, and `y` is a max-min strategy."

(7) is `minimize v subject to Ax ≤ 1v, x ∈ X`, (8) is `maximize u subject to y⊤A ≥ u1⊤,
y ∈ Y`, with `X`, `Y` the mixed-strategy simplices (4), (5).

**Formalization Note** "Optimal `x, v` for (7)" is the published `IsMinMaxStrategy A x v` and
"optimal `y, u` for (8)" is `IsMaxMinStrategy A y u` (`ZeroSumLP.DantzigExt`), which are by
definition a min-max and a max-min strategy; the content is `u = v`. The statement also asserts
that optimal solutions of (7) and (8) exist (the paper notes on p.9 that they exist without LP
duality), so the equality is not vacuous. `0 < m`, `0 < n` are the standing assumption (p.4). -/
theorem theorem_2_p2o_stage3 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (x : Fin n → ℝ) (v : ℝ), IsMinMaxStrategy A x v) ∧
      (∃ (y : Fin m → ℝ) (u : ℝ), IsMaxMinStrategy A y u) ∧
      ∀ (x : Fin n → ℝ) (v : ℝ) (y : Fin m → ℝ) (u : ℝ),
        IsMinMaxStrategy A x v → IsMaxMinStrategy A y u → u = v := by
          have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          have hneM : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
          have hneN : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
          refine ⟨?_, ?_, ?_⟩
          · -- existence of min-max
            let g : (Fin n → ℝ) → ℝ := fun x => Finset.univ.sup' hneM (fun i => (A *ᵥ x) i)
            have hg : Continuous g := by
              apply Continuous.finset_sup'_apply
              intro i _
              simp only [mulVec, dotProduct]
              fun_prop
            obtain ⟨x0, hx0, hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn
              ⟨_, single_mem_stdSimplex ℝ (⟨0, hn⟩ : Fin n)⟩ hg.continuousOn
            refine ⟨x0, g x0, ⟨⟨fun j => hx0.1 j, hx0.2, fun i => Finset.le_sup' (fun i => (A *ᵥ x0) i) (Finset.mem_univ i)⟩, ?_⟩⟩
            rintro x' v' ⟨h1, h2, h3⟩
            have hx' : x' ∈ stdSimplex ℝ (Fin n) := ⟨fun j => h1 j, h2⟩
            have : g x0 ≤ g x' := hmin hx'
            refine this.trans ?_
            exact Finset.sup'_le _ _ (fun i _ => h3 i)
          · let g : (Fin m → ℝ) → ℝ := fun y => Finset.univ.inf' hneN (fun j => (y ᵥ* A) j)
            have hg : Continuous g := by
              apply Continuous.finset_inf'_apply
              intro i _
              simp only [vecMul, dotProduct]
              fun_prop
            obtain ⟨y0, hy0, hmax⟩ := (isCompact_stdSimplex ℝ (Fin m)).exists_isMaxOn
              ⟨_, single_mem_stdSimplex ℝ (⟨0, hm⟩ : Fin m)⟩ hg.continuousOn
            refine ⟨y0, g y0, ⟨⟨fun j => hy0.1 j, hy0.2, fun i => Finset.inf'_le (fun j => (y0 ᵥ* A) j) (Finset.mem_univ i)⟩, ?_⟩⟩
            rintro y' u' ⟨h1, h2, h3⟩
            have hy' : y' ∈ stdSimplex ℝ (Fin m) := ⟨fun j => h1 j, h2⟩
            have : g y' ≤ g y0 := hmax hy'
            refine le_trans ?_ this
            exact Finset.le_inf' _ _ (fun i _ => h3 i)
          · intro x v y u hx hy
            apply le_antisymm
            · -- weak duality
              obtain ⟨⟨hx1, hx2, hx3⟩, _⟩ := hx
              obtain ⟨⟨hy1, hy2, hy3⟩, _⟩ := hy
              have e1 : u = ∑ j, x j * u := by rw [← Finset.sum_mul, hx2, one_mul]
              have e2 : v = ∑ i, y i * v := by rw [← Finset.sum_mul, hy2, one_mul]
              have key : ∑ j, x j * (y ᵥ* A) j = ∑ i, y i * (A *ᵥ x) i := by
                simp only [vecMul, mulVec, dotProduct, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
              have l1 : ∑ j, x j * u ≤ ∑ j, x j * (y ᵥ* A) j :=
                Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hy3 j) (hx1 j))
              have l2 : ∑ i, y i * (A *ᵥ x) i ≤ ∑ i, y i * v :=
                Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx3 i) (hy1 i))
              linarith
            · -- strong duality
              suffices H : ∃ x' : Fin n → ℝ, 0 ≤ x' ∧ ∑ j, x' j = 1 ∧ A *ᵥ x' ≤ fun _ => u by
                obtain ⟨x', h⟩ := H
                exact hx.2 x' u h
              by_contra H
              push Not at H
              set S : Set (Fin m → ℝ) := (Matrix.mulVecLin A) '' stdSimplex ℝ (Fin n) with hS
              set T : Set (Fin m → ℝ) := Set.Iic (fun _ => u) with hT
              have hSc : Convex ℝ S := (convex_stdSimplex ℝ (Fin n)).linear_image _
              have hSk : IsCompact S := (isCompact_stdSimplex ℝ (Fin n)).image
                (Matrix.mulVecLin A).continuous_of_finiteDimensional
              have hTc : Convex ℝ T := convex_Iic _
              have hTk : IsClosed T := isClosed_Iic
              have hdisj : Disjoint S T := by
                rw [Set.disjoint_left]
                rintro z ⟨x', hx', rfl⟩ hz
                exact H x' (fun j => hx'.1 j) hx'.2 hz
              obtain ⟨f, a, b, hfa, hab, hfb⟩ := geometric_hahn_banach_compact_closed hSc hSk hTc hTk hdisj
              let w : Fin m → ℝ := fun i => - f (Pi.single i 1)
              have hf : ∀ z : Fin m → ℝ, f z = - ∑ i, z i * w i := by
                intro z
                conv_lhs => rw [pi_eq_sum_univ' z]
                rw [map_sum]
                simp only [map_smul, smul_eq_mul, w]
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl (fun i _ => by ring)
              have hw0 : ∀ i, 0 ≤ w i := by
                intro i
                by_contra hneg
                push Not at hneg
                set c := f (Pi.single i 1) with hc
                have hcpos : 0 < c := by simp only [w] at hneg; linarith
                have hb1 : b < f (fun _ => u) := hfb _ (by rw [hT, Set.mem_Iic])
                set t := (f (fun _ => u) - b) / c with ht
                have htpos : 0 ≤ t := div_nonneg (by linarith) hcpos.le
                have hmem : ((fun _ => u) - t • Pi.single i 1 : Fin m → ℝ) ∈ T := by
                  rw [hT, Set.mem_Iic]
                  intro k
                  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                  have : 0 ≤ t * (Pi.single i (1:ℝ) : Fin m → ℝ) k := by
                    apply mul_nonneg htpos
                    rw [Pi.single_apply]; split_ifs <;> norm_num
                  linarith
                have := hfb _ hmem
                rw [map_sub, map_smul, smul_eq_mul, ← hc, ht, div_mul_cancel₀ _ hcpos.ne'] at this
                linarith
              have hcol : ∀ j, u * ∑ i, w i < ∑ i, w i * A i j := by
                intro j
                have hmem : Matrix.mulVecLin A (Pi.single j 1) ∈ S :=
                  ⟨_, single_mem_stdSimplex ℝ j, rfl⟩
                have h1 := hfa _ hmem
                have h2 := hfb (fun _ => u) (by rw [hT, Set.mem_Iic])
                rw [hf] at h1 h2
                have e : ∀ i, (Matrix.mulVecLin A (Pi.single j 1)) i = A i j := by
                  intro i
                  simp [mulVec, dotProduct, Pi.single_apply]
                simp only [e] at h1
                rw [Finset.mul_sum]
                have : ∑ i, A i j * w i = ∑ i, w i * A i j := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
                have : ∑ i, u * w i = ∑ i, w i * u := Finset.sum_congr rfl (fun i _ => mul_comm _ _)
                linarith
              set s := ∑ i, w i with hs
              have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => hw0 i)
              have hspos : 0 < s := by
                rcases hs0.lt_or_eq with h | h
                · exact h
                · exfalso
                  have hz : ∀ i ∈ Finset.univ, w i = 0 :=
                    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw0 i)).1 h.symm
                  have := hcol ⟨0, hn⟩
                  rw [← h] at this
                  simp [hz] at this
              let yh : Fin m → ℝ := fun i => w i / s
              have hyh : ∀ j, u < (yh ᵥ* A) j := by
                intro j
                have e : (yh ᵥ* A) j = (∑ i, w i * A i j) / s := by
                  simp only [vecMul, dotProduct, yh, Finset.sum_div]
                  refine Finset.sum_congr rfl (fun i _ => by ring)
                rw [e, lt_div_iff₀ hspos]
                linarith [hcol j]
              let u' := Finset.univ.inf' hneN (fun j => (yh ᵥ* A) j)
              have hu' : u < u' := (Finset.lt_inf'_iff _).2 (fun j _ => hyh j)
              have hfeas : 0 ≤ yh ∧ ∑ i, yh i = 1 ∧ (fun _ => u') ≤ yh ᵥ* A := by
                refine ⟨fun i => div_nonneg (hw0 i) hs0, ?_, fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
                simp only [yh, ← Finset.sum_div]
                exact div_self hspos.ne'
              have := hy.2 yh u' hfeas
              linarith

end StengelZeroSum.Supplement

theorem solution : type_of% @StengelZeroSum.Supplement.theorem_2_p2o_stage3 := @StengelZeroSum.Supplement.theorem_2_p2o_stage3
