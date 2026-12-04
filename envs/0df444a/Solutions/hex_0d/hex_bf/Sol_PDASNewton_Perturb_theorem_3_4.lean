-- Prove2me | solution 1 for PDASNewton.Perturb.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:52:43.775154+00:00
-- url     : https://prove2.me/submissions/954fa1ab-a821-4328-b3ef-cdb5c6e6d732

import Mathlib
import Definitions.hex_9d.hex_ca.Def_PDASNewton_Perturb_Setting

open Filter Topology Matrix

namespace PDASRootSol

open PDASNewton.MMatrix

variable {n : ℕ}

lemma entry_le_oneNorm (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |K i j| ≤ PDASNewton.Perturb.oneNorm K := by
  unfold PDASNewton.Perturb.oneNorm
  have h1 : |K i j| ≤ ∑ i', |K i' j| :=
    Finset.single_le_sum (f := fun i' => |K i' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : (∑ i', |K i' j|).toNNReal ≤
      Finset.univ.sup (fun j : Fin n => (∑ i, |K i j|).toNNReal) :=
    Finset.le_sup (f := fun j : Fin n => (∑ i, |K i j|).toNNReal) (Finset.mem_univ j)
  calc |K i j| ≤ ∑ i', |K i' j| := h1
    _ ≤ ((∑ i', |K i' j|).toNNReal : ℝ) := Real.le_coe_toNNReal _
    _ ≤ _ := NNReal.coe_le_coe.mpr h2

/-- A principal block of an M-matrix is monotone: `M_S v ≥ 0 → v ≥ 0`. -/
lemma principal_monotone (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M)
    (S : Finset (Fin n)) (v : S → ℝ) (hv : ∀ i, 0 ≤ (principal M S *ᵥ v) i) :
    ∀ i, 0 ≤ v i := by
  obtain ⟨hdet, hoff, hinv⟩ := hM
  set x : Fin n → ℝ := M⁻¹ *ᵥ (fun _ => 1) with hx
  have hMx : M *ᵥ x = fun _ => 1 := by
    rw [hx, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hx0 : ∀ j, 0 ≤ x j := fun j => by
    simp only [hx, mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg (fun l _ => hinv j l)
  have hxpos : ∀ j, 0 < x j := by
    intro j
    rcases (hx0 j).lt_or_eq with h | h
    · exact h
    exfalso
    have hrow : ∀ l, M⁻¹ j l = 0 := by
      have hs : ∑ l, M⁻¹ j l = 0 := by
        rw [h]; simp only [hx, mulVec, dotProduct, mul_one]
      intro l
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hinv j l)).mp hs l (Finset.mem_univ l)
    have h1 : (M⁻¹ * M) j j = 1 := by rw [nonsing_inv_mul _ hdet]; simp
    rw [mul_apply] at h1
    simp [hrow] at h1
  by_contra hneg
  push Not at hneg
  obtain ⟨i1, hi1⟩ := hneg
  have : Nonempty S := ⟨i1⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i : S => v i / x i)
  set t := v i0 / x i0 with ht
  have htneg : t < 0 := lt_of_le_of_lt (hi0 i1) (div_neg_of_neg_of_pos hi1 (hxpos _))
  have hvt : ∀ j : S, t * x j ≤ v j := fun j => by
    have := hi0 j
    rwa [le_div_iff₀ (hxpos _)] at this
  have hvi0 : v i0 = t * x i0 := by rw [ht, div_mul_cancel₀ _ (hxpos _).ne']
  -- the S-part of `M x` at row i0 is at least 1
  have hSx : 1 ≤ ∑ j : S, M i0 j * x j := by
    have hrow : ∑ j, M i0 j * x j = 1 := by
      have := congrFun hMx i0; simpa [mulVec, dotProduct] using this
    rw [← Finset.sum_add_sum_compl S (fun j => M i0 j * x j)] at hrow
    rw [Finset.sum_coe_sort S (fun j => M i0 j * x j)]
    have : ∑ j ∈ Sᶜ, M i0 j * x j ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      have hne : (i0 : Fin n) ≠ j := by
        intro h; rw [← h] at hj; exact (Finset.mem_compl.mp hj) i0.2
      exact mul_nonpos_of_nonpos_of_nonneg (hoff _ _ hne) (hx0 j)
    linarith
  have hw : ∑ j : S, M i0 j * (v j - t * x j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j = i0
    · subst hj; simp [hvi0]
    · have hne : (i0 : Fin n) ≠ j := fun h => hj (Subtype.ext h).symm
      exact mul_nonpos_of_nonpos_of_nonneg (hoff _ _ hne) (by linarith [hvt j])
  have hv0 := hv i0
  have hexp : (principal M S *ᵥ v) i0 =
      ∑ j : S, M i0 j * (v j - t * x j) + t * ∑ j : S, M i0 j * x j := by
    simp only [mulVec, dotProduct, PDASNewton.MMatrix.principal, submatrix_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have : t * ∑ j : S, M i0 j * x j ≤ t := by nlinarith
  linarith

lemma principal_det (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M)
    (S : Finset (Fin n)) : IsUnit (principal M S).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv0
  funext i
  have h1 := principal_monotone M hM S v (fun i => by simp [hv]) i
  have h2 := principal_monotone M hM S (-v) (fun i => by simp [mulVec_neg, hv]) i
  simp at h2
  simp; linarith

lemma principal_inv_nonneg (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M)
    (S : Finset (Fin n)) (i j : S) : 0 ≤ (principal M S)⁻¹ i j := by
  have hd := principal_det M hM S
  have h := principal_monotone M hM S ((principal M S)⁻¹ *ᵥ Pi.single j 1) (by
    intro l
    rw [mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]) i
  simpa [mulVec_single] using h

lemma core (M K : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M) (ε B : ℝ)
    (hε0 : 0 ≤ ε) (hB0 : 0 ≤ B) (hεB : ε * B ≤ 1 / 4) (hKe : ∀ i j, |K i j| ≤ ε)
    (hBS : ∀ S : Finset (Fin n), ∑ i : S, ∑ l : S, |(principal M S)⁻¹ i l| ≤ B)
    (S : Finset (Fin n)) (d e : Fin n → ℝ) (hAd : (M + K) *ᵥ d + e = 0)
    (hdA : ∀ j ∈ Sᶜ, d j ≤ 0) (heS : ∀ i ∈ S, 0 ≤ e i) (hne : d ≠ 0) :
    ∑ i, d i < 0 := by
  set N := (PDASNewton.MMatrix.principal M S)⁻¹ with hN
  have hNM : N * PDASNewton.MMatrix.principal M S = 1 := nonsing_inv_mul _ (principal_det M hM S)
  have hN0 : ∀ i j, 0 ≤ N i j := principal_inv_nonneg M hM S
  set x : S → ℝ := fun i => d i with hx
  set u : S → ℝ := fun i => -(∑ j ∈ Sᶜ, M i j * d j) - e i with hu
  set r : S → ℝ := fun i => -(∑ j, K i j * d j) with hr
  have hPx : PDASNewton.MMatrix.principal M S *ᵥ x = u + r := by
    funext i
    have hrow := congrFun hAd i
    simp only [mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      Pi.add_apply, Pi.zero_apply] at hrow
    rw [← Finset.sum_add_sum_compl S (fun j => M i j * d j)] at hrow
    simp only [mulVec, dotProduct, PDASNewton.MMatrix.principal, submatrix_apply, hx, hu, hr,
      Pi.add_apply]
    rw [Finset.sum_coe_sort S (fun j => M i j * d j)]
    linarith
  have hxN : x = N *ᵥ u + N *ᵥ r := by
    rw [← mulVec_add, ← hPx, mulVec_mulVec, hNM, one_mulVec]
  set z := N *ᵥ u with hz
  set w := N *ᵥ r with hw
  have hu0 : ∀ l, u l ≤ 0 := by
    intro l
    have h1 : 0 ≤ ∑ j ∈ Sᶜ, M l j * d j := by
      apply Finset.sum_nonneg
      intro j hj
      have hne : (l : Fin n) ≠ j := by
        intro h; rw [← h] at hj; exact (Finset.mem_compl.mp hj) l.2
      exact mul_nonneg_of_nonpos_of_nonpos (hM.2.1 _ _ hne) (hdA j hj)
    have h2 := heS l l.2
    simp only [hu]; linarith
  have hz0 : ∀ i, z i ≤ 0 := fun i => by
    simp only [hz, mulVec, dotProduct]
    exact Finset.sum_nonpos (fun l _ => mul_nonpos_of_nonneg_of_nonpos (hN0 _ _) (hu0 l))
  set D := ∑ j, |d j| with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hr' : ∀ l, |r l| ≤ ε * D := by
    intro l
    simp only [hr, abs_neg, hDdef, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hKe _ _) (abs_nonneg _)
  have hNr : ∑ i, |w i| ≤ ε * B * D := by
    calc ∑ i, |w i| ≤ ∑ i : S, ∑ l : S, |N i l| * (ε * D) := by
          apply Finset.sum_le_sum; intro i _
          simp only [hw, mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hr' l) (abs_nonneg _)
      _ = (∑ i : S, ∑ l : S, |N i l|) * (ε * D) := by simp only [Finset.sum_mul]
      _ ≤ B * (ε * D) := mul_le_mul_of_nonneg_right (hBS S) (by positivity)
      _ = ε * B * D := by ring
  set X := ∑ i : S, |x i| with hXdef
  set Y := ∑ j ∈ Sᶜ, |d j| with hYdef
  set Zs := ∑ i, |z i| with hZdef
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hZ0 : 0 ≤ Zs := by positivity
  have hDXY : D = X + Y := by
    rw [hDdef, ← Finset.sum_add_sum_compl S (fun j => |d j|), hXdef, hx,
      Finset.sum_coe_sort S (fun j => |d j|)]
  have hYd : ∑ j ∈ Sᶜ, d j = -Y := by
    rw [hYdef, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [abs_of_nonpos (hdA j hj), neg_neg]
  have hsum : ∑ i, d i = ∑ i : S, x i + ∑ j ∈ Sᶜ, d j := by
    rw [← Finset.sum_add_sum_compl S (fun j => d j), hx, Finset.sum_coe_sort S (fun j => d j)]
  have hzs : ∑ i, z i = -Zs := by
    rw [hZdef, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [abs_of_nonpos (hz0 i), neg_neg]
  have hxs : ∑ i : S, x i ≤ -Zs + ε * B * D := by
    have : ∑ i : S, x i = ∑ i, z i + ∑ i, w i := by
      rw [← Finset.sum_add_distrib, hxN]; rfl
    have hw' : ∑ i, w i ≤ ∑ i, |w i| := Finset.sum_le_sum fun i _ => le_abs_self _
    linarith
  have hX : X ≤ Zs + ε * B * D := by
    have : X ≤ ∑ i, |z i| + ∑ i, |w i| := by
      rw [hXdef, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      rw [show x i = z i + w i from congrFun hxN i]
      exact abs_add_le _ _
    linarith
  have hρ0 : 0 ≤ ε * B := by positivity
  have ha : ε * B * X ≤ X / 4 := by nlinarith
  have hb : ε * B * Y ≤ Y / 4 := by nlinarith
  have hDsplit : ε * B * D = ε * B * X + ε * B * Y := by rw [hDXY]; ring
  by_contra hcon
  push Not at hcon
  have hZ : Zs = 0 := by linarith
  have hY : Y = 0 := by linarith
  have hXz : X = 0 := by linarith
  have hDz : D = 0 := by linarith
  apply hne
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (d j))).mp hDz j
    (Finset.mem_univ j)
  exact abs_eq_zero.mp this

lemma step_congr (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ)
    (y lam y' lam' a b : Fin n → ℝ)
    (h : PDASNewton.Local.activeSet c ψ y lam = PDASNewton.Local.activeSet c ψ y' lam')
    (hs : PDASNewton.Local.IsStep A f ψ c y lam a b) :
    PDASNewton.Local.IsStep A f ψ c y' lam' a b := by
  have hi : ∀ i, 0 < lam i + c * (y i - ψ i) ↔ 0 < lam' i + c * (y' i - ψ i) := by
    intro i
    have := Finset.ext_iff.mp h i
    simpa [PDASNewton.Local.activeSet] using this
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, fun i hp => h2 i ((hi i).mpr hp), fun i hp => h3 i ?_⟩
  by_contra hc
  push Not at hc
  exact absurd ((hi i).mp hc) (not_lt.mpr hp)

lemma sol_iff_fix (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (y lam : Fin n → ℝ) :
    PDASNewton.Local.IsSolution A f ψ c y lam ↔ PDASNewton.Local.IsStep A f ψ c y lam y lam := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hp => ?_, fun i hp => ?_⟩
    · have := h2 i
      rw [max_eq_right hp.le] at this
      have : c * (y i - ψ i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc.ne'
      · linarith
    · have := h2 i
      rw [max_eq_left hp] at this
      linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i => ?_⟩
    by_cases hp : 0 < lam i + c * (y i - ψ i)
    · rw [h2 i hp, max_eq_right (by rw [h2 i hp] at hp; exact hp.le)]; ring
    · rw [h3 i (not_lt.mp hp), max_eq_left]
      · ring
      · have := h3 i (not_lt.mp hp); push Not at hp; linarith

lemma sol_facts (A : Matrix (Fin n) (Fin n) ℝ) (f ψ : Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (y lam : Fin n → ℝ) (h : PDASNewton.Local.IsSolution A f ψ c y lam) (i : Fin n) :
    0 ≤ lam i ∧ y i ≤ ψ i ∧ (0 < lam i → y i = ψ i) := by
  have h2 := h.2 i
  have hl : 0 ≤ lam i := by have := le_max_left 0 (lam i + c * (y i - ψ i)); linarith
  have hy : c * (y i - ψ i) ≤ 0 := by
    have := le_max_right 0 (lam i + c * (y i - ψ i)); linarith
  refine ⟨hl, ?_, fun hp => ?_⟩
  · by_contra hh; push Not at hh; nlinarith
  · have hm : max 0 (lam i + c * (y i - ψ i)) ≠ 0 := by linarith
    rcases max_choice 0 (lam i + c * (y i - ψ i)) with hq | hq
    · exact absurd hq hm
    · rw [hq] at h2
      have : c * (y i - ψ i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hc.ne'
      · linarith

end PDASRootSol

open PDASRootSol in
theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : PDASNewton.Perturb.IsMMatrix M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : Matrix (Fin n) (Fin n) ℝ, PDASNewton.Perturb.oneNorm K < ε →
      ∀ (f ψ : Fin n → ℝ) (c : ℝ), 0 < c →
        (∃! p : (Fin n → ℝ) × (Fin n → ℝ), PDASNewton.Local.IsSolution (M + K) f ψ c p.1 p.2) ∧
        (∀ y lam : Fin n → ℝ,
          ∃! q : (Fin n → ℝ) × (Fin n → ℝ), PDASNewton.Local.IsStep (M + K) f ψ c y lam q.1 q.2) ∧
        (∀ ystar lamstar : Fin n → ℝ, PDASNewton.Local.IsSolution (M + K) f ψ c ystar lamstar →
          ∀ y lam : ℕ → Fin n → ℝ, PDASNewton.Local.IsRun (M + K) f ψ c y lam →
            Tendsto (fun k => (y k, lam k)) atTop (𝓝 (ystar, lamstar))) := by
  set B : ℝ := ∑ S : Finset (Fin n), ∑ i : S, ∑ j : S,
    |(PDASNewton.MMatrix.principal M S)⁻¹ i j| with hB
  have hB0 : 0 ≤ B := by positivity
  have hBS : ∀ S : Finset (Fin n), ∑ i : S, ∑ l : S,
      |(PDASNewton.MMatrix.principal M S)⁻¹ i l| ≤ B := fun S =>
    Finset.single_le_sum (f := fun S : Finset (Fin n) => ∑ i : S, ∑ j : S,
      |(PDASNewton.MMatrix.principal M S)⁻¹ i j|) (fun _ _ => by positivity) (Finset.mem_univ S)
  refine ⟨1 / (4 * (B + 1)), by positivity, ?_⟩
  intro K hK f ψ c hc
  set ε : ℝ := 1 / (4 * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεB : ε * B ≤ 1 / 4 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hKe : ∀ i j, |K i j| ≤ ε := fun i j => (entry_le_oneNorm K i j).trans hK.le
  have C := core M K hM ε B hε0.le hB0 hεB hKe hBS
  have Z : ∀ (S T : Finset (Fin n)) (d e : Fin n → ℝ), (M + K) *ᵥ d + e = 0 →
      (∀ j ∈ Sᶜ, d j ≤ 0) → (∀ i ∈ S, 0 ≤ e i) → (∀ j ∈ Tᶜ, 0 ≤ d j) → (∀ i ∈ T, e i ≤ 0) →
      d = 0 ∧ e = 0 := by
    intro S T d e h1 h2 h3 h4 h5
    have hd : d = 0 := by
      by_contra hne
      have a := C S d e h1 h2 h3 hne
      have b := C T (-d) (-e) (by rw [mulVec_neg, ← neg_add, h1, neg_zero])
        (fun j hj => by simp [h4 j hj]) (fun i hi => by simp [h5 i hi]) (neg_ne_zero.mpr hne)
      simp only [Pi.neg_apply, Finset.sum_neg_distrib] at b
      linarith
    refine ⟨hd, ?_⟩
    rw [hd, mulVec_zero, zero_add] at h1
    exact h1
  have hdiff : ∀ y1 l1 y2 l2 : Fin n → ℝ, (M + K) *ᵥ y1 + l1 = f → (M + K) *ᵥ y2 + l2 = f →
      (M + K) *ᵥ (y2 - y1) + (l2 - l1) = 0 := by
    intro y1 l1 y2 l2 h1 h2
    rw [mulVec_sub]
    have : (M + K) *ᵥ y2 + l2 - ((M + K) *ᵥ y1 + l1) = 0 := by rw [h1, h2, sub_self]
    rw [← this]; abel
  -- uniqueness of a step
  have step_unique : ∀ y lam y1 l1 y2 l2 : Fin n → ℝ,
      PDASNewton.Local.IsStep (M + K) f ψ c y lam y1 l1 →
      PDASNewton.Local.IsStep (M + K) f ψ c y lam y2 l2 → y1 = y2 ∧ l1 = l2 := by
    intro y lam y1 l1 y2 l2 ⟨h1, a1, i1⟩ ⟨h2, a2, i2⟩
    set S := Finset.univ.filter (fun i => lam i + c * (y i - ψ i) ≤ 0) with hS
    have hmem : ∀ j, j ∈ Sᶜ → 0 < lam j + c * (y j - ψ j) := by
      intro j hj; simpa [hS] using hj
    have hmem' : ∀ j, j ∈ S → lam j + c * (y j - ψ j) ≤ 0 := by
      intro j hj; simpa [hS] using hj
    obtain ⟨hd, he⟩ := Z S S (y2 - y1) (l2 - l1) (hdiff y1 l1 y2 l2 h1 h2)
      (fun j hj => by simp [a1 j (hmem j hj), a2 j (hmem j hj)])
      (fun i hi => by simp [i1 i (hmem' i hi), i2 i (hmem' i hi)])
      (fun j hj => by simp [a1 j (hmem j hj), a2 j (hmem j hj)])
      (fun i hi => by simp [i1 i (hmem' i hi), i2 i (hmem' i hi)])
    exact ⟨(sub_eq_zero.mp hd).symm, (sub_eq_zero.mp he).symm⟩
  -- existence of a step
  have step_exists : ∀ y lam : Fin n → ℝ, ∃ q : (Fin n → ℝ) × (Fin n → ℝ),
      PDASNewton.Local.IsStep (M + K) f ψ c y lam q.1 q.2 := by
    intro y lam
    classical
    let P : Fin n → Prop := fun i => 0 < lam i + c * (y i - ψ i)
    let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
      { toFun := fun q => ((M + K) *ᵥ q.1 + q.2, fun i => if P i then q.1 i else q.2 i)
        map_add' := by
          intro a b
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel
          · funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
        map_smul' := by
          intro t a
          refine Prod.ext ?_ ?_
          · simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_add, RingHom.id_apply]
          · funext i
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
            split_ifs <;> rfl }
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q hq
      have e1 : (M + K) *ᵥ q.1 + q.2 = 0 := congrArg Prod.fst hq
      have e2 : ∀ i, (if P i then q.1 i else q.2 i) = 0 := fun i =>
        congrFun (congrArg Prod.snd hq) i
      set S := Finset.univ.filter (fun i => ¬ P i) with hS
      have hmem : ∀ j, j ∈ Sᶜ → P j := by intro j hj; simpa [hS] using hj
      have hmem' : ∀ j, j ∈ S → ¬ P j := by intro j hj; simpa [hS] using hj
      have q1 : ∀ j ∈ Sᶜ, q.1 j = 0 := fun j hj => by simpa [hmem j hj] using e2 j
      have q2 : ∀ j ∈ S, q.2 j = 0 := fun j hj => by simpa [hmem' j hj] using e2 j
      obtain ⟨hd, he⟩ := Z S S q.1 q.2 e1 (fun j hj => (q1 j hj).le) (fun i hi => (q2 i hi).ge)
        (fun j hj => (q1 j hj).ge) (fun i hi => (q2 i hi).le)
      exact Prod.ext hd he
    obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective.mp hinj)
      (f, fun i => if P i then ψ i else 0)
    have e1 : (M + K) *ᵥ q.1 + q.2 = f := congrArg Prod.fst hq
    have e2 : ∀ i, (if P i then q.1 i else q.2 i) = if P i then ψ i else 0 := fun i =>
      congrFun (congrArg Prod.snd hq) i
    refine ⟨q, e1, fun i hp => ?_, fun i hp => ?_⟩
    · simpa [P, hp] using e2 i
    · have : ¬ P i := not_lt.mpr hp
      simpa [this] using e2 i
  -- strict decrease of the merit function along a run
  have merit : ∀ y lam : ℕ → Fin n → ℝ, PDASNewton.Local.IsRun (M + K) f ψ c y lam →
      ∀ k, 1 ≤ k → y (k + 1) ≠ y k → ∑ i, y (k + 1) i < ∑ i, y k i := by
    intro y lam hrun k hk hne
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hA1, hact1, hin1⟩ := hrun k'
    obtain ⟨hA2, hact2, hin2⟩ := hrun (k' + 1)
    set S : Finset (Fin n) :=
      Finset.univ.filter (fun i => lam (k' + 1) i + c * (y (k' + 1) i - ψ i) ≤ 0) with hS
    have hdA : ∀ j ∈ Sᶜ, (y (k' + 1 + 1) - y (k' + 1)) j ≤ 0 := by
      intro j hj
      simp only [hS, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hj
      have h2 := hact2 j hj
      simp only [Pi.sub_apply, h2]
      by_cases ha : 0 < lam k' j + c * (y k' j - ψ j)
      · rw [hact1 j ha]; simp
      · have := hin1 j (not_lt.mp ha)
        rw [this] at hj
        have : 0 < y (k' + 1) j - ψ j := by
          by_contra h; push Not at h; nlinarith
        linarith
    have heS : ∀ i ∈ S, 0 ≤ (lam (k' + 1 + 1) - lam (k' + 1)) i := by
      intro i hi
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Pi.sub_apply, hin2 i hi]
      by_cases ha : 0 < lam k' i + c * (y k' i - ψ i)
      · rw [hact1 i ha] at hi; simp at hi; linarith
      · rw [hin1 i (not_lt.mp ha)]; simp
    have hlt := C S _ _ (hdiff _ _ _ _ hA1 hA2) hdA heS (sub_ne_zero.mpr hne)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at hlt
    linarith
  -- every run becomes stationary at a solution
  have stat : ∀ y lam : ℕ → Fin n → ℝ, PDASNewton.Local.IsRun (M + K) f ψ c y lam →
      ∃ k0, (∀ m, y (k0 + m) = y k0 ∧ lam (k0 + m) = lam k0) ∧
        PDASNewton.Local.IsSolution (M + K) f ψ c (y k0) (lam k0) := by
    intro y lam hrun
    have hex : ∃ k0, 1 ≤ k0 ∧ y (k0 + 1) = y k0 := by
      by_contra hcon
      push Not at hcon
      have hanti : StrictAnti (fun k => ∑ i, y (k + 1) i) :=
        strictAnti_nat_of_succ_lt (fun k => merit y lam hrun (k + 1) (by omega)
          (hcon (k + 1) (by omega)))
      obtain ⟨a, b, hab, hg⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun k => PDASNewton.Local.activeSet c ψ (y (k + 1)) (lam (k + 1)))
      have key : ∀ a b, a < b → PDASNewton.Local.activeSet c ψ (y (a + 1)) (lam (a + 1)) =
          PDASNewton.Local.activeSet c ψ (y (b + 1)) (lam (b + 1)) → False := by
        intro a b hlt hgab
        have h1 := step_congr _ _ _ _ _ _ _ _ _ _ hgab (hrun (a + 1))
        have := (step_unique _ _ _ _ _ _ h1 (hrun (b + 1))).1
        have h3 := hanti (show a + 1 < b + 1 by omega)
        simp only at h3
        rw [this] at h3
        exact lt_irrefl _ h3
      rcases lt_or_gt_of_ne hab with h | h
      · exact key a b h hg
      · exact key b a h hg.symm
    obtain ⟨k0, hk0, hy⟩ := hex
    obtain ⟨k', rfl⟩ : ∃ k', k0 = k' + 1 := ⟨k0 - 1, by omega⟩
    have hl : lam (k' + 1 + 1) = lam (k' + 1) := by
      have h1 := (hrun k').1
      have h2 := (hrun (k' + 1)).1
      rw [hy] at h2
      rw [← h1] at h2
      exact add_left_cancel h2
    have hfix : PDASNewton.Local.IsStep (M + K) f ψ c (y (k' + 1)) (lam (k' + 1))
        (y (k' + 1)) (lam (k' + 1)) := by
      have := hrun (k' + 1); rwa [hy, hl] at this
    refine ⟨k' + 1, fun m => ?_, (sol_iff_fix _ _ _ _ hc _ _).mpr hfix⟩
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hrun (k' + 1 + m)
      rw [ih.1, ih.2] at h
      have := step_unique _ _ _ _ _ _ h hfix
      rw [← add_assoc]
      exact this
  -- uniqueness of the solution
  have sol_unique : ∀ y1 l1 y2 l2 : Fin n → ℝ,
      PDASNewton.Local.IsSolution (M + K) f ψ c y1 l1 →
      PDASNewton.Local.IsSolution (M + K) f ψ c y2 l2 → y1 = y2 ∧ l1 = l2 := by
    intro y1 l1 y2 l2 h1 h2
    have F1 := sol_facts _ _ _ _ hc _ _ h1
    have F2 := sol_facts _ _ _ _ hc _ _ h2
    set S := Finset.univ.filter (fun i => l1 i ≤ 0) with hS
    set T := Finset.univ.filter (fun i => l2 i ≤ 0) with hT
    have mS : ∀ j, j ∈ Sᶜ → 0 < l1 j := by intro j hj; simpa [hS] using hj
    have mS' : ∀ j, j ∈ S → l1 j ≤ 0 := by intro j hj; simpa [hS] using hj
    have mT : ∀ j, j ∈ Tᶜ → 0 < l2 j := by intro j hj; simpa [hT] using hj
    have mT' : ∀ j, j ∈ T → l2 j ≤ 0 := by intro j hj; simpa [hT] using hj
    obtain ⟨hd, he⟩ := Z S T (y2 - y1) (l2 - l1) (hdiff y1 l1 y2 l2 h1.1 h2.1)
      (fun j hj => by
        simp only [Pi.sub_apply, (F1 j).2.2 (mS j hj)]; linarith [(F2 j).2.1])
      (fun i hi => by simp only [Pi.sub_apply]; linarith [mS' i hi, (F2 i).1])
      (fun j hj => by
        simp only [Pi.sub_apply, (F2 j).2.2 (mT j hj)]; linarith [(F1 j).2.1])
      (fun i hi => by simp only [Pi.sub_apply]; linarith [mT' i hi, (F1 i).1])
    exact ⟨(sub_eq_zero.mp hd).symm, (sub_eq_zero.mp he).symm⟩
  have step_eu : ∀ y lam : Fin n → ℝ, ∃! q : (Fin n → ℝ) × (Fin n → ℝ),
      PDASNewton.Local.IsStep (M + K) f ψ c y lam q.1 q.2 := by
    intro y lam
    obtain ⟨q, hq⟩ := step_exists y lam
    refine ⟨q, hq, fun q' hq' => ?_⟩
    obtain ⟨h1, h2⟩ := step_unique _ _ _ _ _ _ hq' hq
    exact Prod.ext h1 h2
  refine ⟨?_, step_eu, ?_⟩
  · choose st hst using step_exists
    let seq : ℕ → (Fin n → ℝ) × (Fin n → ℝ) := fun k =>
      Nat.rec (0, 0) (fun _ p => st p.1 p.2) k
    have hrun : PDASNewton.Local.IsRun (M + K) f ψ c (fun k => (seq k).1) (fun k => (seq k).2) :=
      fun k => hst (seq k).1 (seq k).2
    obtain ⟨k0, -, hsol⟩ := stat _ _ hrun
    refine ⟨seq k0, hsol, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := sol_unique _ _ _ _ hp hsol
    exact Prod.ext h1 h2
  · intro ystar lamstar hstar y lam hrun
    obtain ⟨k0, hconst, hsol⟩ := stat y lam hrun
    obtain ⟨h1, h2⟩ := sol_unique _ _ _ _ hsol hstar
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨k0, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = k0 + m := ⟨k - k0, by omega⟩
    rw [(hconst m).1, (hconst m).2, h1, h2]
