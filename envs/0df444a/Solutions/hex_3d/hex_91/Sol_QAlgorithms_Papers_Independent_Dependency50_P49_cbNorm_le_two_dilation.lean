-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P49.cbNorm_le_two_dilation
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-13T06:22:46.367864+00:00
-- url     : https://prove2.me/submissions/fee5da4c-bf4c-401f-a817-b1323c13867b

import Definitions.hex_93.hex_69.Def_QAlgorithms_Papers_Independent_Dependency50_P49

open QAlgorithms
open QAlgorithms.Papers
open QAlgorithms.Papers.Independent
open QAlgorithms.Papers.Independent.Dependency50
open QAlgorithms.Papers.Independent.Dependency50.P49

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Kronecker Topology ENNReal Matrix.Norms.L2Operator
open Filter
open QAlgorithms.Papers.Independent.Information100.P75 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P50 (coefficientMap)
open QAlgorithms.Papers.Independent.Information100.P08 (maximallyMixed)
open QAlgorithms.Papers.Independent.Information100.P50 (amplify schattenNorm)

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

/-- Heisenberg form of the trace dual, in entries. -/
lemma heis_form {a b e : ℕ} (T : MatrixMap (Fin b) (Fin a)) (V : Matrix (Fin b × Fin e) (Fin a) ℂ)
    (hV : QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T) V) :
    ∀ (Y : Matrix (Fin b) (Fin b) ℂ) (x y : Fin a),
      T Y x y = ∑ i, ∑ j, ∑ k, conj (V (i, k) x) * Y i j * V (j, k) y := by
  have hent : ∀ i j (x y : Fin a), T (Matrix.single j i 1) y x
      = ∑ k, V (i, k) x * conj (V (j, k) y) := by
    intro i j x y
    have h := congrFun (congrFun (congrArg (fun f => f (Matrix.single x y (1:ℂ))) hV.2) i) j
    simp only [QAlgorithms.Papers.Independent.Information100.P71.dilationMap, traceDual,
      coefficientMap] at h
    have h2 : traceRight (V * Matrix.single x y (1:ℂ) * Vᴴ) i j
        = ∑ k, V (i, k) x * conj (V (j, k) y) := by
      simp [traceRight, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
        ite_and, Finset.sum_ite_eq, Finset.mul_sum, mul_comm]
    have h3 : traceDual T (Matrix.single x y (1:ℂ)) i j
        = ∑ a, ∑ b, T (Matrix.single j i 1) b a * Matrix.single x y (1:ℂ) a b := rfl
    rw [h2] at h
    have h4 := h.trans h3
    simp [Matrix.single_apply, ite_and] at h4
    exact h4.symm
  intro Y x y
  have hY : Y = ∑ i, ∑ j, Y i j • Matrix.single i j (1:ℂ) := by
    have := Matrix.matrix_eq_sum_single Y
    simpa [Matrix.smul_single] using this
  conv_lhs => rw [hY]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hent j i y x]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma bil_bound {R : Type} [Fintype R] [DecidableEq R] (X : Matrix R R ℂ) (a b : EuclideanSpace ℂ R) :
    ‖star a.ofLp ⬝ᵥ (X *ᵥ b.ofLp)‖ ≤ ‖X‖ * ‖a‖ * ‖b‖ := by
  have h1 : star a.ofLp ⬝ᵥ (X *ᵥ b.ofLp) = inner ℂ a (WithLp.toLp 2 (X *ᵥ b.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [h1]
  calc _ ≤ ‖a‖ * ‖(WithLp.toLp 2 (X *ᵥ b.ofLp) : EuclideanSpace ℂ R)‖ := norm_inner_le_norm _ _
    _ ≤ ‖a‖ * (‖X‖ * ‖b‖) := by gcongr; exact Matrix.l2_opNorm_mulVec X b
    _ = _ := by ring

/-- The lifted Kraus block `1 ⊗ V_k`. -/
def Lk {m a b e : ℕ} (V : Matrix (Fin b × Fin e) (Fin a) ℂ) (k : Fin e) :
    Matrix (Fin m × Fin b) (Fin m × Fin a) ℂ :=
  Matrix.of fun r s => if r.1 = s.1 then V (r.2, k) s.2 else 0

lemma Lk_mulVec {m a b e : ℕ} (V : Matrix (Fin b × Fin e) (Fin a) ℂ) (k : Fin e)
    (u : Fin m × Fin a → ℂ) (p : Fin m) (i : Fin b) :
    (Lk V k *ᵥ u) (p, i) = (V *ᵥ (fun x => u (p, x))) (i, k) := by
  simp [Lk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

lemma sq_sum_le {m a b e : ℕ} (V : Matrix (Fin b × Fin e) (Fin a) ℂ) (u : EuclideanSpace ℂ (Fin m × Fin a)) :
    ∑ k : Fin e, ‖(WithLp.toLp 2 (Lk V k *ᵥ u.ofLp) : EuclideanSpace ℂ (Fin m × Fin b))‖ ^ 2
      ≤ ‖V‖ ^ 2 * ‖u‖ ^ 2 := by
  have h1 : ∀ k : Fin e, ‖(WithLp.toLp 2 (Lk V k *ᵥ u.ofLp) : EuclideanSpace ℂ (Fin m × Fin b))‖ ^ 2
      = ∑ p : Fin m, ∑ i : Fin b, ‖(V *ᵥ (fun x => u.ofLp (p, x))) (i, k)‖ ^ 2 := by
    intro k
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [WithLp.ofLp_toLp, Lk_mulVec]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p : Fin m, ∑ k : Fin e, ∑ i : Fin b, ‖(V *ᵥ (fun x => u.ofLp (p, x))) (i, k)‖ ^ 2
      = ‖(WithLp.toLp 2 (V *ᵥ (fun x => u.ofLp (p, x))) : EuclideanSpace ℂ (Fin b × Fin e))‖ ^ 2 := by
    intro p
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h2]
  have h3 : ‖u‖ ^ 2 = ∑ p : Fin m, ‖(WithLp.toLp 2 (fun x => u.ofLp (p, x)) : EuclideanSpace ℂ (Fin a))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := Matrix.l2_opNorm_mulVec V (WithLp.toLp 2 (fun x => u.ofLp (p, x)) : EuclideanSpace ℂ (Fin a))
  calc _ ≤ (‖V‖ * ‖(WithLp.toLp 2 (fun x => u.ofLp (p, x)) : EuclideanSpace ℂ (Fin a))‖) ^ 2 := by
        gcongr
        exact this
    _ = _ := by ring

lemma sum_cs {e : ℕ} (f g : Fin e → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ k, f k ^ 2 ≤ A ^ 2) (hg : ∑ k, g k ^ 2 ≤ B ^ 2) (f0 : ∀ k, 0 ≤ f k) (g0 : ∀ k, 0 ≤ g k) :
    ∑ k, f k * g k ≤ A * B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have h0 : 0 ≤ ∑ k, f k * g k := Finset.sum_nonneg fun k _ => mul_nonneg (f0 k) (g0 k)
  have h1 : (∑ k, f k * g k) ^ 2 ≤ (A * B) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ A ^ 2 * B ^ 2 := mul_le_mul hf hg (Finset.sum_nonneg fun k _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ h0 (mul_nonneg hA hB) two_ne_zero).1 h1

lemma pair_bound {m a b e : ℕ} (X : Matrix (Fin m × Fin b) (Fin m × Fin b) ℂ)
    (V V' : Matrix (Fin b × Fin e) (Fin a) ℂ) (u v : EuclideanSpace ℂ (Fin m × Fin a)) :
    ∑ k : Fin e, ‖star (Lk V k *ᵥ u.ofLp) ⬝ᵥ (X *ᵥ (Lk V' k *ᵥ v.ofLp))‖
      ≤ ‖X‖ * (‖V‖ * ‖u‖) * (‖V'‖ * ‖v‖) := by
  have h1 : ∀ k : Fin e, ‖star (Lk V k *ᵥ u.ofLp) ⬝ᵥ (X *ᵥ (Lk V' k *ᵥ v.ofLp))‖
      ≤ ‖X‖ * (‖(WithLp.toLp 2 (Lk V k *ᵥ u.ofLp) : EuclideanSpace ℂ (Fin m × Fin b))‖ *
        ‖(WithLp.toLp 2 (Lk V' k *ᵥ v.ofLp) : EuclideanSpace ℂ (Fin m × Fin b))‖) := by
    intro k
    have := bil_bound X (WithLp.toLp 2 (Lk V k *ᵥ u.ofLp)) (WithLp.toLp 2 (Lk V' k *ᵥ v.ofLp))
    simp only [WithLp.ofLp_toLp] at this
    linarith
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  gcongr
  apply sum_cs _ _ _ _ (by positivity) (by positivity)
  · calc _ ≤ ‖V‖ ^ 2 * ‖u‖ ^ 2 := sq_sum_le V u
      _ = _ := by ring
  · calc _ ≤ ‖V'‖ ^ 2 * ‖v‖ ^ 2 := sq_sum_le V' v
      _ = _ := by ring
  · intro k; positivity
  · intro k; positivity

lemma Lk_sub {m a b e : ℕ} (V V' : Matrix (Fin b × Fin e) (Fin a) ℂ) (k : Fin e) :
    (Lk V k : Matrix (Fin m × Fin b) (Fin m × Fin a) ℂ) - Lk V' k = Lk (V - V') k := by
  ext r s
  simp only [Lk, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma amp_eq {a b e m : ℕ} (T : MatrixMap (Fin b) (Fin a)) (V : Matrix (Fin b × Fin e) (Fin a) ℂ)
    (h : ∀ (Y : Matrix (Fin b) (Fin b) ℂ) (x y : Fin a),
      T Y x y = ∑ i, ∑ j, ∑ k, conj (V (i, k) x) * Y i j * V (j, k) y)
    (X : Matrix (Fin m × Fin b) (Fin m × Fin b) ℂ) :
    amplify T m X = ∑ k, (Lk (m := m) V k)ᴴ * X * Lk (m := m) V k := by
  ext ⟨p, x⟩ ⟨q, y⟩
  change T (Matrix.of fun i i' => X (p, i) (q, i')) x y = _
  rw [h]
  simp [Lk, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
  simp only [apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul, Finset.sum_mul]
  have h5 : ∀ c j, (∑ x_3 : Fin m, ∑ x_4 : Fin b, if x_3 = p then
      (starRingEnd ℂ) (V (x_4, c) x) * X (x_3, x_4) (q, j) * V (j, c) y else 0)
      = ∑ x_4 : Fin b, (starRingEnd ℂ) (V (x_4, c) x) * X (p, x_4) (q, j) * V (j, c) y := by
    intro c j
    rw [Finset.sum_comm]
    simp
  simp only [h5]
  refine Eq.trans Finset.sum_comm (Eq.trans ?_ Finset.sum_comm)
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma iso_norm_le {a b e : ℕ} (V : Matrix (Fin b × Fin e) (Fin a) ℂ) (h : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [h] at h1
  have h2 : ‖(1 : Matrix (Fin a) (Fin a) ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin a))
    convert this using 2
    simp [Matrix.toEuclideanCLM]
    rfl
  nlinarith [norm_nonneg V]

lemma sesq {R S : Type} [Fintype R] [Fintype S] (X : Matrix R R ℂ) (L L' : Matrix R S ℂ)
    (w v : S → ℂ) :
    star w ⬝ᵥ ((L'ᴴ * X * L) *ᵥ v) = star (L' *ᵥ w) ⬝ᵥ (X *ᵥ (L *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma amp_bound {a b e m : ℕ} (T1 T2 : MatrixMap (Fin b) (Fin a))
    (V1 V2 : Matrix (Fin b × Fin e) (Fin a) ℂ)
    (h1 : ∀ (Y : Matrix (Fin b) (Fin b) ℂ) (x y : Fin a),
      T1 Y x y = ∑ i, ∑ j, ∑ k, conj (V1 (i, k) x) * Y i j * V1 (j, k) y)
    (h2 : ∀ (Y : Matrix (Fin b) (Fin b) ℂ) (x y : Fin a),
      T2 Y x y = ∑ i, ∑ j, ∑ k, conj (V2 (i, k) x) * Y i j * V2 (j, k) y)
    (hV1 : V1ᴴ * V1 = 1) (hV2 : V2ᴴ * V2 = 1)
    (X : Matrix (Fin m × Fin b) (Fin m × Fin b) ℂ) (hX : specNorm X ≤ 1) :
    specNorm (amplify (T1 - T2) m X) ≤ 2 * specNorm (V1 - V2) := by
  have hX' : ‖X‖ ≤ 1 := hX
  have hn1 := iso_norm_le V1 hV1
  have hn2 := iso_norm_le V2 hV2
  have hA : amplify (T1 - T2) m X = ∑ k, ((Lk (m := m) V1 k)ᴴ * X * Lk (m := m) V1 k
      - (Lk (m := m) V2 k)ᴴ * X * Lk (m := m) V2 k) := by
    rw [Finset.sum_sub_distrib, ← amp_eq T1 V1 h1, ← amp_eq T2 V2 h2]
    ext ⟨p, x⟩ ⟨q, y⟩
    rfl
  have hd : 0 ≤ ‖V1 - V2‖ := norm_nonneg _
  show ‖amplify (T1 - T2) m X‖ ≤ 2 * ‖V1 - V2‖
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set w : EuclideanSpace ℂ (Fin m × Fin a) := (Matrix.toEuclideanCLM (n := Fin m × Fin a) (𝕜 := ℂ)) (amplify (T1 - T2) m X) v with hw
  have hw' : w.ofLp = amplify (T1 - T2) m X *ᵥ v.ofLp := by
    rw [hw]; exact Matrix.ofLp_toEuclideanCLM _ _
  have key : ‖w‖ * ‖w‖ ≤ 2 * ‖V1 - V2‖ * ‖v‖ * ‖w‖ := by
    have e1 : ‖w‖ * ‖w‖ = ‖star w.ofLp ⬝ᵥ (amplify (T1 - T2) m X *ᵥ v.ofLp)‖ := by
      rw [← hw']
      have h0 : star w.ofLp ⬝ᵥ w.ofLp = inner ℂ w w := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct_comm]
      rw [h0, inner_self_eq_norm_sq_to_K]
      simp [sq]
    have e2 : star w.ofLp ⬝ᵥ (amplify (T1 - T2) m X *ᵥ v.ofLp)
        = ∑ k : Fin e, (star (Lk (m := m) (V1 - V2) k *ᵥ w.ofLp) ⬝ᵥ (X *ᵥ (Lk (m := m) V1 k *ᵥ v.ofLp))
          + star (Lk (m := m) V2 k *ᵥ w.ofLp) ⬝ᵥ (X *ᵥ (Lk (m := m) (V1 - V2) k *ᵥ v.ofLp))) := by
      rw [hA, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.sub_mulVec, dotProduct_sub, sesq, sesq, ← Lk_sub]
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [e1, e2]
    have b1 := pair_bound X (V1 - V2) V1 w v
    have b2 := pair_bound X V2 (V1 - V2) w v
    calc _ ≤ ∑ k : Fin e, (‖star (Lk (m := m) (V1 - V2) k *ᵥ w.ofLp) ⬝ᵥ (X *ᵥ (Lk (m := m) V1 k *ᵥ v.ofLp))‖
          + ‖star (Lk (m := m) V2 k *ᵥ w.ofLp) ⬝ᵥ (X *ᵥ (Lk (m := m) (V1 - V2) k *ᵥ v.ofLp))‖) :=
          norm_sum_le_of_le _ fun k _ => norm_add_le _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ ‖X‖ * (‖V1 - V2‖ * ‖w‖) * (‖V1‖ * ‖v‖) + ‖X‖ * (‖V2‖ * ‖w‖) * (‖V1 - V2‖ * ‖v‖) := add_le_add b1 b2
      _ ≤ 2 * ‖V1 - V2‖ * ‖v‖ * ‖w‖ := by
        have := norm_nonneg w
        have := norm_nonneg v
        have := norm_nonneg X
        have h3 : ‖X‖ * ‖V1‖ ≤ 1 := by nlinarith [norm_nonneg V1]
        have h4 : ‖X‖ * ‖V2‖ ≤ 1 := by nlinarith [norm_nonneg V2]
        have h5 : 0 ≤ ‖V1 - V2‖ * ‖w‖ * ‖v‖ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h3 h5, mul_le_mul_of_nonneg_right h4 h5]
  change ‖w‖ ≤ 2 * ‖V1 - V2‖ * ‖v‖
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]; positivity
  · have := le_of_mul_le_mul_right (by linarith [key] : ‖w‖ * ‖w‖ ≤ (2 * ‖V1 - V2‖ * ‖v‖) * ‖w‖) h0
    linarith

theorem solution {a b e : ℕ} (he : 0 < e)
    (T1 T2 : MatrixMap (Fin b) (Fin a))
    (hT1 : IsQuantumChannel T1) (hT2 : IsQuantumChannel T2)
    (V1 V2 : Matrix (Fin b × Fin e) (Fin a) ℂ)
    (hV1 : QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T1) V1)
    (hV2 : QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T2) V2) :
    QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤ : ℝ≥0∞) (T1 - T2) ≤ 2 * specNorm (V1 - V2) := by
  unfold QAlgorithms.Papers.Independent.Information100.P50.cbNorm
  apply Real.sSup_le
  · rintro v ⟨m, X, hX, rfl⟩
    have hX' : specNorm X ≤ 1 := by simpa [QAlgorithms.Papers.Independent.Information100.P50.schattenNorm] using hX
    have hb : schattenNorm (⊤ : ℝ≥0∞) (amplify (T1 - T2) m X) = specNorm (amplify (T1 - T2) m X) := by
      simp [QAlgorithms.Papers.Independent.Information100.P50.schattenNorm]
    rw [hb]
    exact amp_bound T1 T2 V1 V2 (heis_form T1 V1 hV1) (heis_form T2 V2 hV2) hV1.1 hV2.1 X hX'
  · have : (0 : ℝ) ≤ specNorm (V1 - V2) := by unfold specNorm; exact norm_nonneg _
    linarith
end
