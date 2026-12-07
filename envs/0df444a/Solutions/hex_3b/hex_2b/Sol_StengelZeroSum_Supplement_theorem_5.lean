-- Prove2me | solution 1 for StengelZeroSum.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:29:43.703479+00:00
-- url     : https://prove2.me/submissions/5edbcb8e-f278-471f-9e1f-ab8a651b64b9

import Mathlib
import Definitions.hex_d8.hex_2a.Def_ZeroSumLP_DantzigExt_MatrixGame
import Definitions.hex_a4.hex_97.Def_VanderbeiLP_StrictComp_PrimalDualPair
import Definitions.hex_dd.hex_5e.Def_StengelZeroSum_Supplement_dantzigGame

open Matrix ZeroSumLP.DantzigExt VanderbeiLP.StrictComp

open StengelZeroSum
open StengelZeroSum.Supplement

/-- **Theorem 5 (Dantzig)**, von Stengel, *Zero-Sum Games and Linear Programming Duality*, arXiv:2205.11196v6, Theorem 5, p.13:
"Let `A ∈ ℝ^{m×n}`, `b ∈ ℝ^m`, `c ∈ ℝ^n`. Consider the zero-sum game with the payoff matrix
`B` (with `k = m + n + 1` rows and columns) defined by (35). Then `B` has value zero, with a
min-max strategy `z = (y, x, t) ∈ ℝ^m × ℝ^n × ℝ` that is also a max-min strategy, with
`Bz ≤ 0`. If `z_k = t > 0` then `x(1/t)` is an optimal solution to the primal LP (1) and
`y(1/t)` is an optimal solution to dual LP (2). If `(Bz)_k < 0` then `t = 0` and at least one
of the LPs (1) or (2) is infeasible."

Stated as four conjuncts: (1) the reals `v` that are a value of `B` are exactly `0`;
(2) some `z` is a min-max strategy of `B` with min-max value `0`, a max-min strategy with
max-min value `0`, and `Bz ≤ 0`; (3) and (4) the two "If" clauses, for **every** min-max
strategy `z` of `B`.

**Formalization Note** `B` is `dantzigGame A b c`, indexed `(Fin m ⊕ Fin n) ⊕ Unit` in the
order `(y, x, t)`: `y_i = z (.inl (.inl i))`, `x_j = z (.inl (.inr j))`, `t = z_k = z (.inr ())`,
and `(Bz)_k = (B *ᵥ z) (.inr ())`. "Value" and "min-max/max-min strategy" are the published
`IsGameValue`, `IsMinMaxStrategy`, `IsMaxMinStrategy` of (7), (8). The paper's clauses speak of
the `z` just exhibited; here they are asserted for every min-max strategy `z` (with its min-max
value `v`), which contains the paper's case. (1), (2) are the LPs of `VanderbeiLP.StrictComp`.
`0 < m`, `0 < n` are the standing assumption (p.4). -/
theorem solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) :
    (∀ v : ℝ, IsGameValue (dantzigGame A b c) v ↔ v = 0) ∧
    (∃ z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ,
      IsMinMaxStrategy (dantzigGame A b c) z 0 ∧ IsMaxMinStrategy (dantzigGame A b c) z 0 ∧
        dantzigGame A b c *ᵥ z ≤ 0) ∧
    (∀ (z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ) (v : ℝ), IsMinMaxStrategy (dantzigGame A b c) z v →
      0 < z (.inr ()) →
        PrimalOptimal A b c (fun j => z (.inl (.inr j)) / z (.inr ())) ∧
          DualOptimal A b c (fun i => z (.inl (.inl i)) / z (.inr ()))) ∧
    (∀ (z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ) (v : ℝ), IsMinMaxStrategy (dantzigGame A b c) z v →
      (dantzigGame A b c *ᵥ z) (.inr ()) < 0 →
        z (.inr ()) = 0 ∧
          ((¬ ∃ x : Fin n → ℝ, PrimalFeasible A b x) ∨
            (¬ ∃ y : Fin m → ℝ, DualFeasible A c y))) := by
              have key : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (B : Matrix ι ι ℝ),
                  (∀ r s, B r s = - B s r) → ∃ z : ι → ℝ, 0 ≤ z ∧ ∑ j, z j = 1 ∧ B *ᵥ z ≤ 0 := by
                intro ι _ _ _ B hskew
                by_contra hne
                push_neg at hne
                let K : Set (ι → ℝ) := (fun z => -(B *ᵥ z)) '' stdSimplex ℝ ι
                have hKconv : Convex ℝ K := by
                  have : K = (-(Matrix.mulVecLin B)) '' stdSimplex ℝ ι := by
                    ext w; simp [K]
                  rw [this]; exact (convex_stdSimplex ℝ ι).linear_image _
                have hKcomp : IsCompact K :=
                  (isCompact_stdSimplex ℝ ι).image (by fun_prop)
                have hdisj : Disjoint K (ProperCone.positive ℝ (ι → ℝ) : Set (ι → ℝ)) := by
                  rw [Set.disjoint_left]
                  rintro w ⟨z, ⟨hz0, hz1⟩, rfl⟩ hw
                  simp only [SetLike.mem_coe, ProperCone.mem_positive] at hw
                  have := hne z (fun j => hz0 j) hz1
                  apply this
                  intro r
                  have := hw r
                  simp at this
                  simpa using this
                obtain ⟨f, hfC, hfK⟩ := ProperCone.hyperplane_separation _ hKconv hKcomp hdisj
                let p : ι → ℝ := fun r => f (Pi.single r 1)
                have hp0 : ∀ r, 0 ≤ p r := fun r => hfC _ (by
                  simp only [ProperCone.mem_positive]; exact Pi.single_nonneg.mpr zero_le_one)
                have hf : ∀ w, f w = ∑ r, w r * p r := by
                  intro w
                  conv_lhs => rw [← Finset.univ_sum_single w]
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  have : Pi.single r (w r) = w r • (Pi.single r 1 : ι → ℝ) := by
                    rw [← Pi.single_smul]; simp
                  rw [this, map_smul, smul_eq_mul]
                have hpos : ∀ z ∈ stdSimplex ℝ ι, 0 < ∑ r, (B *ᵥ z) r * p r := by
                  intro z hz
                  have := hfK _ ⟨z, hz, rfl⟩
                  rw [hf] at this
                  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at this
                  linarith
                -- sum of p
                have hsum : 0 < ∑ r, p r := by
                  obtain ⟨r0⟩ := ‹Nonempty ι›
                  have := hpos (Pi.single r0 1) ⟨fun j => (Pi.single_nonneg.mpr zero_le_one : (0:ι → ℝ) ≤ Pi.single r0 1) j, by simp⟩
                  rcases (Finset.sum_nonneg (fun r _ => hp0 r)).lt_or_eq with h | h
                  · exact h
                  · exfalso
                    have hz : ∀ r, p r = 0 := fun r =>
                      (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hp0 r)).mp h.symm r (Finset.mem_univ _)
                    simp [hz] at this
                set S := ∑ r, p r
                have hzq : (fun r => p r / S) ∈ stdSimplex ℝ ι :=
                  ⟨fun r => div_nonneg (hp0 r) hsum.le, by rw [← Finset.sum_div]; exact div_self hsum.ne'⟩
                have h1 := hpos _ hzq
                have hzero : ∑ r, (B *ᵥ p) r * p r = 0 := by
                  have : ∑ r, (B *ᵥ p) r * p r = ∑ r, ∑ s, B r s * p s * p r := by
                    simp [Matrix.mulVec, dotProduct, Finset.sum_mul]
                  have h2 : ∑ r, ∑ s, B r s * p s * p r = - ∑ r, ∑ s, B r s * p s * p r := by
                    conv_rhs => rw [Finset.sum_comm]
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [hskew s r]; ring
                  linarith
                have : ∑ r, (B *ᵥ (fun r => p r / S)) r * (p r) = (∑ r, (B *ᵥ p) r * p r) / S := by
                  have : (fun r => p r / S) = S⁻¹ • p := by ext r; simp [div_eq_inv_mul]
                  rw [this, Matrix.mulVec_smul, Finset.sum_div]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  simp [div_eq_inv_mul]; ring
                rw [this, hzero, zero_div] at h1
                exact lt_irrefl _ h1
              set B := dantzigGame A b c with hBdef
              have hskew : ∀ r s, B r s = - B s r := by
                rintro ((i|j)|u) ((i'|j')|u') <;> simp [hBdef, dantzigGame]
              have hquad : ∀ z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ, ∑ r, z r * (B *ᵥ z) r = 0 := by
                intro p
                have : ∑ r, p r * (B *ᵥ p) r = ∑ r, ∑ s, B r s * p s * p r := by
                  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
                have h2 : ∑ r, ∑ s, B r s * p s * p r = - ∑ r, ∑ s, B r s * p s * p r := by
                  conv_rhs => rw [Finset.sum_comm]
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [hskew s r]; ring
                linarith
              have hvecMul : ∀ z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ, z ᵥ* B = -(B *ᵥ z) := by
                intro z; ext s
                simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.neg_apply, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun r _ => by rw [hskew r s]; ring
              haveI : Nonempty ((Fin m ⊕ Fin n) ⊕ Unit) := ⟨.inr ()⟩
              obtain ⟨z0, hz00, hz01, hz0B⟩ := key B hskew
              have hlow : ∀ (z' : (Fin m ⊕ Fin n) ⊕ Unit → ℝ) (v' : ℝ),
                  (0 ≤ z' ∧ ∑ j, z' j = 1 ∧ B *ᵥ z' ≤ fun _ => v') → 0 ≤ v' := by
                rintro z' v' ⟨h0, h1, hle⟩
                have : ∑ r, z' r * (B *ᵥ z') r ≤ ∑ r, z' r * v' :=
                  Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hle r) (h0 r)
                rw [hquad, ← Finset.sum_mul, h1, one_mul] at this
                exact this
              have hmm0 : IsMinMaxStrategy B z0 0 := ⟨⟨hz00, hz01, hz0B⟩, fun x' v' h => hlow x' v' h⟩
              have hval : ∀ z v, IsMinMaxStrategy B z v → v = 0 := fun z v h =>
                le_antisymm (h.2 z0 0 ⟨hz00, hz01, hz0B⟩) (hlow z v h.1)
              have hBy : ∀ (z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ) i, (B *ᵥ z) (.inl (.inl i)) =
                  (A *ᵥ (fun j => z (.inl (.inr j)))) i - b i * z (.inr ()) := by
                intro z i
                simp [hBdef, dantzigGame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
                ring
              have hBx : ∀ (z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ) j, (B *ᵥ z) (.inl (.inr j)) =
                  -(Aᵀ *ᵥ (fun i => z (.inl (.inl i)))) j + c j * z (.inr ()) := by
                intro z j
                simp [hBdef, dantzigGame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
              have hBt : ∀ (z : (Fin m ⊕ Fin n) ⊕ Unit → ℝ), (B *ᵥ z) (.inr ()) =
                  b ⬝ᵥ (fun i => z (.inl (.inl i))) - c ⬝ᵥ (fun j => z (.inl (.inr j))) := by
                intro z
                simp [hBdef, dantzigGame, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
                ring
              have hweak : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (b' : Fin m → ℝ) (c' : Fin n → ℝ),
                  (∀ j, 0 ≤ x j) → (∀ i, (A *ᵥ x) i ≤ b' i) → (∀ i, 0 ≤ y i) →
                  (∀ j, c' j ≤ (Aᵀ *ᵥ y) j) → c' ⬝ᵥ x ≤ b' ⬝ᵥ y := by
                intro x y b' c' hx hAx hy hAy
                calc c' ⬝ᵥ x ≤ (Aᵀ *ᵥ y) ⬝ᵥ x :=
                      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAy j) (hx j)
                  _ = y ⬝ᵥ (A *ᵥ x) := by
                      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
                  _ ≤ y ⬝ᵥ b' := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAx i) (hy i)
                  _ = b' ⬝ᵥ y := dotProduct_comm _ _
              refine ⟨fun v => ⟨fun ⟨z, hz⟩ => hval z v hz, fun h => h ▸ ⟨z0, hmm0⟩⟩, ?_, ?_, ?_⟩
              · refine ⟨z0, hmm0, ⟨⟨hz00, hz01, fun s => ?_⟩, fun y' u' ⟨hy0, hy1, hyu⟩ => ?_⟩, hz0B⟩
                · rw [hvecMul]; simpa using hz0B s
                · have : ∑ s, y' s * u' ≤ ∑ s, y' s * (y' ᵥ* B) s :=
                    Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hyu s) (hy0 s)
                  rw [← Finset.sum_mul, hy1, one_mul, hvecMul] at this
                  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hquad, neg_zero] at this
                  exact this
              · intro z v hz ht
                have hv := hval z v hz
                subst hv
                obtain ⟨⟨h0, h1, hle⟩, -⟩ := hz
                set t := z (.inr ())
                set xv : Fin n → ℝ := fun j => z (.inl (.inr j))
                set yv : Fin m → ℝ := fun i => z (.inl (.inl i))
                have hx' : (fun j => z (.inl (.inr j)) / t) = t⁻¹ • xv := by
                  ext j; simp [xv, div_eq_inv_mul]
                have hy' : (fun i => z (.inl (.inl i)) / t) = t⁻¹ • yv := by
                  ext i; simp [yv, div_eq_inv_mul]
                rw [hx', hy']
                have hti : 0 < t⁻¹ := inv_pos.mpr ht
                have hAx : ∀ i, (A *ᵥ (t⁻¹ • xv)) i ≤ b i := by
                  intro i
                  have := hle (.inl (.inl i))
                  rw [hBy] at this
                  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ ht]
                  simp only at this
                  linarith
                have hAy : ∀ j, c j ≤ (Aᵀ *ᵥ (t⁻¹ • yv)) j := by
                  intro j
                  have := hle (.inl (.inr j))
                  rw [hBx] at this
                  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ ht]
                  simp only at this
                  linarith
                have hxnn : ∀ j, 0 ≤ (t⁻¹ • xv) j := fun j => mul_nonneg hti.le (h0 _)
                have hynn : ∀ i, 0 ≤ (t⁻¹ • yv) i := fun i => mul_nonneg hti.le (h0 _)
                have hbc : b ⬝ᵥ (t⁻¹ • yv) ≤ c ⬝ᵥ (t⁻¹ • xv) := by
                  have := hle (.inr ())
                  rw [hBt] at this
                  simp only at this
                  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
                  exact mul_le_mul_of_nonneg_left (by linarith) hti.le
                have hPF : PrimalFeasible A b (t⁻¹ • xv) :=
                  ⟨hxnn, fun i => by simp only [primalSlack, Pi.sub_apply, sub_nonneg]; exact hAx i⟩
                have hDF : DualFeasible A c (t⁻¹ • yv) :=
                  ⟨hynn, fun j => by simp only [dualSlack, Pi.sub_apply, sub_nonneg]; exact hAy j⟩
                refine ⟨⟨hPF, fun x' hx' => ?_⟩, ⟨hDF, fun y' hy' => ?_⟩⟩
                · refine le_trans (hweak x' _ b c hx'.1 (fun i => ?_) hynn hAy) hbc
                  have := hx'.2 i; simp only [primalSlack, Pi.sub_apply, sub_nonneg] at this; exact this
                · refine le_trans hbc (hweak _ y' b c hxnn hAx hy'.1 (fun j => ?_))
                  have := hy'.2 j; simp only [dualSlack, Pi.sub_apply, sub_nonneg] at this; exact this
              · intro z v hz hBk
                have hv := hval z v hz
                subst hv
                obtain ⟨⟨h0, h1, hle⟩, -⟩ := hz
                have hterms := (Finset.sum_eq_zero_iff_of_nonpos (fun r _ =>
                  mul_nonpos_of_nonneg_of_nonpos (h0 r) (hle r))).mp (hquad z)
                have ht0 : z (.inr ()) = 0 := by
                  have := hterms (.inr ()) (Finset.mem_univ _)
                  rcases mul_eq_zero.mp this with h | h
                  · exact h
                  · exact absurd h hBk.ne
                refine ⟨ht0, ?_⟩
                by_contra hcon
                push_neg at hcon
                obtain ⟨⟨x'', hx''⟩, ⟨y'', hy''⟩⟩ := hcon
                have hAx : ∀ i, (A *ᵥ (fun j => z (.inl (.inr j)))) i ≤ (0 : Fin m → ℝ) i := by
                  intro i
                  have := hle (.inl (.inl i))
                  rw [hBy, ht0] at this
                  simp only [mul_zero, sub_zero] at this
                  simpa using this
                have hAy : ∀ j, (0 : Fin n → ℝ) j ≤ (Aᵀ *ᵥ (fun i => z (.inl (.inl i)))) j := by
                  intro j
                  have := hle (.inl (.inr j))
                  rw [hBx, ht0] at this
                  simp only [mul_zero, add_zero] at this
                  simp only [Pi.zero_apply]
                  have := this; simp at this; linarith
                have e1 := hweak _ y'' 0 c (fun j => h0 _) hAx hy''.1 (fun j => by
                  have := hy''.2 j; simp only [dualSlack, Pi.sub_apply, sub_nonneg] at this; exact this)
                have e2 := hweak x'' _ b 0 hx''.1 (fun i => by
                  have := hx''.2 i; simp only [primalSlack, Pi.sub_apply, sub_nonneg] at this; exact this)
                  (fun i => h0 _) hAy
                rw [hBt] at hBk
                simp only [zero_dotProduct] at e1 e2
                linarith
