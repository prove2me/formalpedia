-- Prove2me | solution 1 for MatDiffQ.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:19:43.673571+00:00
-- url     : https://prove2.me/submissions/552153ad-bc19-4859-b15f-c861b4c53edc

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix
open scoped Matrix.Norms.L2Operator
open MatDiffQ

section aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def entryL (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma entryL_apply (i j : ι) (M : Matrix ι ι ℂ) : entryL i j M = M i j := rfl

private lemma entry_deriv {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (i j : ι) : HasDerivAt (fun s => f s i j) (f' i j) t :=
  (entryL i j).hasFDerivAt.comp_hasDerivAt t hf

private lemma entry_cont {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f) (i j : ι) :
    Continuous (fun s => f s i j) :=
  (entryL i j).continuous.comp hf

private lemma mat_of_entries {Y : ℝ → Matrix ι ι ℂ} {Y' : Matrix ι ι ℂ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t) :
    HasDerivWithinAt Y Y' s t := by
  have hY : Y = fun u => ∑ i, ∑ j, (Y u i j) • Matrix.single i j (1 : ℂ) := by
    funext u
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Y u)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hY' : Y' = ∑ i, ∑ j, (Y' i j) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y']
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hY, hY']
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).smul_const _

private lemma expT_eq (u : ℝ) (Y : Matrix ι ι ℂ) : expT u Y = NormedSpace.exp (u • Y) := by
  unfold expT mexp
  rw [Complex.coe_smul]

private lemma expT_deriv (Y : Matrix ι ι ℂ) (u : ℝ) :
    HasDerivAt (fun s => expT s Y) (Y * expT u Y) u := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y u
  simp only [← expT_eq] at h
  exact h

private lemma expT_deriv' (Y : Matrix ι ι ℂ) (u : ℝ) :
    HasDerivAt (fun s => expT s Y) (expT u Y * Y) u := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
  simp only [← expT_eq] at h
  exact h

private lemma expT_zero (Y : Matrix ι ι ℂ) : expT 0 Y = 1 := by
  simp [expT, mexp]

end aux

section main

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℂ)

/-- the integrand `f(u) = e^{uA†} C e^{uB}` -/
private noncomputable def fI (u : ℝ) : Matrix ι ι ℂ := expT u Aᴴ * C * expT u B

private lemma fI_deriv (u : ℝ) : HasDerivAt (fI A B C) (Aᴴ * fI A B C u + fI A B C u * B) u := by
  have h := ((expT_deriv Aᴴ u).mul_const C).mul (expT_deriv' B u)
  have e : Aᴴ * expT u Aᴴ * C * expT u B + expT u Aᴴ * C * (expT u B * B) =
      Aᴴ * fI A B C u + fI A B C u * B := by simp only [fI, Matrix.mul_assoc]
  rw [e] at h
  exact h

private lemma fI_cont : Continuous (fI A B C) :=
  continuous_iff_continuousAt.2 (fun u => (fI_deriv A B C u).continuousAt)

private lemma fI_zero : fI A B C 0 = C := by simp [fI, expT_zero]

private lemma solX_eq (t : ℝ) :
    solX A B C D t = matInt (fI A B C) 0 t + expT t Aᴴ * D * expT t B := by
  unfold solX
  congr 1
  ext i j
  unfold matInt
  have := intervalIntegral.integral_comp_sub_left (fun x => fI A B C x i j) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at this
  exact this

private lemma int_entry_cont (i j : ι) : Continuous (fun u => fI A B C u i j) :=
  entry_cont (fI_cont A B C) i j

private lemma key (t : ℝ) : Aᴴ * matInt (fI A B C) 0 t + matInt (fI A B C) 0 t * B + C = fI A B C t := by
  have hFTC : ∀ i j, ∫ u in (0 : ℝ)..t, (Aᴴ * fI A B C u + fI A B C u * B) i j =
      fI A B C t i j - fI A B C 0 i j := by
    intro i j
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      exact entry_deriv (fI_deriv A B C x) i j
    · apply Continuous.intervalIntegrable
      exact entry_cont ((continuous_const.mul (fI_cont A B C)).add
        ((fI_cont A B C).mul continuous_const)) i j
  ext i j
  have hint : ∀ k l, IntervalIntegrable (fun u => fI A B C u k l) MeasureTheory.volume 0 t :=
    fun k l => (int_entry_cont A B C k l).intervalIntegrable _ _
  have e1 : (Aᴴ * matInt (fI A B C) 0 t) i j = ∫ u in (0 : ℝ)..t, (Aᴴ * fI A B C u) i j := by
    simp only [Matrix.mul_apply, matInt]
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hint k j).const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
  have e2 : (matInt (fI A B C) 0 t * B) i j = ∫ u in (0 : ℝ)..t, (fI A B C u * B) i j := by
    simp only [Matrix.mul_apply, matInt]
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hint i k).mul_const _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_mul_const]
  have hi1 : IntervalIntegrable (fun u => (Aᴴ * fI A B C u) i j) MeasureTheory.volume 0 t :=
    (entry_cont (continuous_const.mul (fI_cont A B C)) i j).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u => (fI A B C u * B) i j) MeasureTheory.volume 0 t :=
    (entry_cont ((fI_cont A B C).mul continuous_const) i j).intervalIntegrable _ _
  have h3 := hFTC i j
  simp only [Matrix.add_apply] at h3
  rw [intervalIntegral.integral_add hi1 hi2] at h3
  rw [Matrix.add_apply, Matrix.add_apply, e1, e2, h3, fI_zero]
  ring

private lemma solX_deriv (t : ℝ) :
    HasDerivAt (solX A B C D) (Aᴴ * solX A B C D t + solX A B C D t * B + C) t := by
  have hF : HasDerivAt (fun s => matInt (fI A B C) 0 s) (fI A B C t) t := by
    have h : ∀ i j, HasDerivWithinAt (fun s => matInt (fI A B C) 0 s i j) (fI A B C t i j)
        Set.univ t := by
      intro i j
      rw [hasDerivWithinAt_univ]
      have hc := int_entry_cont A B C i j
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    exact hasDerivWithinAt_univ.1 (mat_of_entries h)
  have hE : HasDerivAt (fun s => expT s Aᴴ * D * expT s B)
      (Aᴴ * expT t Aᴴ * D * expT t B + expT t Aᴴ * D * (expT t B * B)) t :=
    ((expT_deriv Aᴴ t).mul_const D).fun_mul (expT_deriv' B t)
  have hX : HasDerivAt (fun s => matInt (fI A B C) 0 s + expT s Aᴴ * D * expT s B)
      (fI A B C t + (Aᴴ * expT t Aᴴ * D * expT t B + expT t Aᴴ * D * (expT t B * B))) t :=
    hF.fun_add hE
  have hfun : solX A B C D = fun s => matInt (fI A B C) 0 s + expT s Aᴴ * D * expT s B := by
    funext s; exact solX_eq A B C D s
  have e : fI A B C t + (Aᴴ * expT t Aᴴ * D * expT t B + expT t Aᴴ * D * (expT t B * B)) =
      Aᴴ * solX A B C D t + solX A B C D t * B + C := by
    rw [solX_eq A B C D t, ← key A B C t]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [e] at hX
  exact hX.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => solX_eq A B C D s))


end main


section eq9

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma expT_add (a b : ℝ) (Y : Matrix ι ι ℂ) : expT (a + b) Y = expT a Y * expT b Y := by
  unfold expT mexp
  rw [show ((a + b : ℝ) : ℂ) • Y = (a : ℂ) • Y + (b : ℂ) • Y by push_cast; rw [add_smul]]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl Y).smul_left _ |>.smul_right _)

private lemma expT_ct (s : ℝ) (Y : Matrix ι ι ℂ) : (expT s Y)ᴴ = expT s Yᴴ := by
  unfold expT mexp
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

private lemma matInt_PQ (P Q : Matrix ι ι ℂ) (g : ℝ → Matrix ι ι ℂ) (hg : Continuous g) (a b : ℝ) :
    matInt (fun τ => P * g τ * Q) a b = P * matInt g a b * Q := by
  ext i j
  simp only [matInt, Matrix.mul_apply]
  have hint : ∀ k l, IntervalIntegrable (fun s => g s k l) MeasureTheory.volume a b :=
    fun k l => (entry_cont hg k l).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl; intro l _
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum]
    · congr 1; apply Finset.sum_congr rfl; intro k _
      rw [intervalIntegral.integral_const_mul]
    · intro k _; exact (hint k l).const_mul _
  · intro l _
    exact ((continuous_finset_sum _ (fun k _ => continuous_const.mul (entry_cont hg k l))).mul
      continuous_const).intervalIntegrable _ _

private lemma part1 (A B C : Matrix ι ι ℂ) (t : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    matInt (fun s => expT (t - s) Aᴴ * C * expT (t - s) B) 0 t =
      ∑ m ∈ Finset.range M, expT (t * m / M) Aᴴ * ICmat A B C (t / M) * expT (t * m / M) B := by
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    exact this.ne'
  have hcv : matInt (fun s => expT (t - s) Aᴴ * C * expT (t - s) B) 0 t = matInt (fI A B C) 0 t := by
    ext i j
    unfold matInt
    have := intervalIntegral.integral_comp_sub_left (fun x => fI A B C x i j) t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at this
    exact this
  rw [hcv]
  have hpiece : ∀ m : ℕ, matInt (fI A B C) (t * m / M) (t * (m + 1 : ℕ) / M) =
      expT (t * m / M) Aᴴ * ICmat A B C (t / M) * expT (t * m / M) B := by
    intro m
    have hshift : matInt (fI A B C) (t * m / M) (t * (m + 1 : ℕ) / M) =
        matInt (fun τ => fI A B C (τ + t * m / M)) 0 (t / M) := by
      ext i j
      unfold matInt
      have := intervalIntegral.integral_comp_add_right (fun x => fI A B C x i j) (t * m / M)
        (a := 0) (b := t / M)
      rw [this]
      congr 1
      · ring
      · push_cast; field_simp; ring
    rw [hshift]
    have hfac : (fun τ => fI A B C (τ + t * m / M)) =
        fun τ => expT (t * m / M) Aᴴ * fI A B C τ * expT (t * m / M) B := by
      funext τ
      unfold fI
      rw [show τ + t * m / M = t * m / M + τ by ring, expT_add, expT_add]
      rw [show expT (t * m / M) B * expT τ B = expT τ B * expT (t * m / M) B by
        rw [← expT_add, ← expT_add, add_comm]]
      simp only [Matrix.mul_assoc]
    rw [hfac, matInt_PQ _ _ _ (fI_cont A B C)]
    rfl
  ext i j
  rw [Matrix.sum_apply]
  simp only [← hpiece]
  unfold matInt
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => t * k / M)
    (n := M) (f := fun x => fI A B C x i j) (μ := MeasureTheory.volume)
    (fun k _ => (int_entry_cont A B C i j).intervalIntegrable _ _)
  simp only [Nat.cast_zero, mul_zero, zero_div] at hadj
  rw [show t * (M : ℝ) / M = t by field_simp] at hadj
  rw [← hadj]


private lemma braket_add (u v : ι → ℂ) (P Q : Matrix ι ι ℂ) :
    braket u (P + Q) v = braket u P v + braket u Q v := by
  unfold braket
  rw [Matrix.add_mulVec, dotProduct_add]

private lemma braket_sum {α : Type} (u v : ι → ℂ) (s : Finset α) (F : α → Matrix ι ι ℂ) :
    braket u (∑ m ∈ s, F m) v = ∑ m ∈ s, braket u (F m) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [braket]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, braket_add, ih]

private lemma braket_smul (u v : ι → ℂ) (c : ℂ) (P : Matrix ι ι ℂ) :
    braket u (c • P) v = c * braket u P v := by
  unfold braket
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma braket_conj (s : ℝ) (A B N : Matrix ι ι ℂ) (ϕ ψ : ι → ℂ) :
    braket ϕ (expT s Aᴴ * N * expT s B) ψ = braket (expT s A *ᵥ ϕ) N (expT s B *ᵥ ψ) := by
  unfold braket
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← expT_ct,
    ← Matrix.star_mulVec]

private lemma rhs_split (M R : ℕ) (u v : Fin (M + R) × ι → ℂ) (blk : Fin (M + R) → Matrix ι ι ℂ) :
    star u ⬝ᵥ ((fun p q => if p.1 = q.1 then blk p.1 p.2 q.2 else 0 :
      Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ) *ᵥ v) =
      ∑ m, braket (fun i => u (m, i)) (blk m) (fun j => v (m, j)) := by
  simp only [dotProduct, Matrix.mulVec, braket, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro i _
  congr 1
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    simp [Ne.symm hb]
  · simp


private lemma part2 (A B C D : Matrix ι ι ℂ) (t : ℝ) (M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (ϕ ψ : ι → ℂ) :
    braket ϕ (solX A B C D t) ψ =
      star (histVec A t M R ϕ) ⬝ᵥ (Ibig A B C D t M R *ᵥ histVec B t M R ψ) := by
  set blk : Fin (M + R) → Matrix ι ι ℂ := fun m =>
    if (m : ℕ) < M then ICmat A B C (t / M) else ((R : ℂ)⁻¹) • D with hblk
  have hI : Ibig A B C D t M R = (fun p q => if p.1 = q.1 then blk p.1 p.2 q.2 else 0 :
      Matrix (Fin (M + R) × ι) (Fin (M + R) × ι) ℂ) := by
    ext p q
    simp only [Ibig, hblk]
    split_ifs <;> simp [div_eq_inv_mul]
  rw [hI, rhs_split, Fin.sum_univ_add]
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have h1 : ∀ m : Fin M, braket (fun i => histVec A t M R ϕ (Fin.castAdd R m, i))
      (blk (Fin.castAdd R m)) (fun j => histVec B t M R ψ (Fin.castAdd R m, j)) =
      braket (expT (t * m / M) A *ᵥ ϕ) (ICmat A B C (t / M)) (expT (t * m / M) B *ᵥ ψ) := by
    intro m
    have hm : ((Fin.castAdd R m : Fin (M + R)) : ℕ) < M := by simp
    simp only [histVec, hblk, Fin.coe_castAdd, m.isLt, if_true]
  have h2 : ∀ r : Fin R, braket (fun i => histVec A t M R ϕ (Fin.natAdd M r, i))
      (blk (Fin.natAdd M r)) (fun j => histVec B t M R ψ (Fin.natAdd M r, j)) =
      (R : ℂ)⁻¹ * braket (expT t A *ᵥ ϕ) D (expT t B *ᵥ ψ) := by
    intro r
    have hm : ¬ (((Fin.natAdd M r : Fin (M + R)) : ℕ) < M) := by simp
    simp only [histVec, hblk, hm, if_false]
    rw [braket_smul]
  rw [Finset.sum_congr rfl (fun m _ => h1 m), Finset.sum_congr rfl (fun r _ => h2 r),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hR0, one_mul]
  -- the left side
  have hX : solX A B C D t = matInt (fun s => expT (t - s) Aᴴ * C * expT (t - s) B) 0 t +
      expT t Aᴴ * D * expT t B := rfl
  rw [hX, part1 A B C t M hM, braket_add, braket_sum, braket_conj]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun m => braket ϕ (expT (t * m / M) Aᴴ * ICmat A B C (t / M) *
    expT (t * m / M) B) ψ) M]
  apply Finset.sum_congr rfl
  intro m _
  rw [braket_conj]

end eq9

/-- **Eqs. (7) and (9)** (arXiv:2605.16195v1, p. 3). For `t ≥ 0`, `M, R ≥ 1`, `h = t/M` and
`I_C = ∫₀ʰ dτ e^{τA†} C e^{τB}`:
(7) `∫₀ᵗ ds e^{(t−s)A†} C e^{(t−s)B} = ∑_{m=0}^{M−1} e^{tA†m/M} I_C e^{tBm/M}`, and
(9) `⟨ϕ|X(t)|ψ⟩ = ⟨ϕ_hist| I |ψ_hist⟩` exactly, with the history vectors
`|ϕ_hist⟩ = ∑_{m<M} |m⟩ e^{tAm/M}|ϕ⟩ + ∑_{m=M}^{M+R−1} |m⟩ e^{tA}|ϕ⟩` (likewise `ψ`, `B`) and
`I = ∑_{m<M} |m⟩⟨m| ⊗ I_C + ∑_{m=M}^{M+R−1} |m⟩⟨m| ⊗ D/R` (Eq. (8)). -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 ≤ t) (M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) (ϕ ψ : ι → ℂ) :
    matInt (fun s => expT (t - s) Aᴴ * C * expT (t - s) B) 0 t =
      ∑ m ∈ Finset.range M, expT (t * m / M) Aᴴ * ICmat A B C (t / M) * expT (t * m / M) B ∧
    braket ϕ (solX A B C D t) ψ =
      star (histVec A t M R ϕ) ⬝ᵥ (Ibig A B C D t M R *ᵥ histVec B t M R ψ) := by
  exact ⟨part1 A B C t M hM, part2 A B C D t M R hM hR ϕ ψ⟩
