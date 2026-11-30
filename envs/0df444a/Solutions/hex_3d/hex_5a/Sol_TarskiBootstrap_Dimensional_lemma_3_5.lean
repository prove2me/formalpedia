-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:57:37.100931+00:00
-- url     : https://prove2.me/submissions/bf63df93-ff99-4ea7-8fce-11e903be1e32

import Definitions.hex_da.hex_83.Def_TarskiBootstrap_Dimensional_ImageAdversary

open scoped Matrix

open TarskiBootstrap.Dimensional

open scoped Classical

open scoped RealInnerProductSpace

/-- Double sums of tensor-product entries factor over the sites. -/
lemma C35_double_sum_prod {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    (φ : ι → S → S → ℝ) :
    ∑ f : ι → S, ∑ g : ι → S, ∏ j, φ j (f j) (g j) = ∏ j, ∑ a, ∑ b, φ j a b := by
  have h1 : ∀ f : ι → S, ∑ g : ι → S, ∏ j, φ j (f j) (g j) = ∏ j, ∑ b, φ j (f j) b := by
    intro f
    rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun j b => φ j (f j) b),
      Fintype.piFinset_univ]
  simp only [h1]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun j a => ∑ b, φ j a b),
    Fintype.piFinset_univ]

lemma C35_sum_prod {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    (φ : ι → S → ℝ) :
    ∑ f : ι → S, ∏ j, φ j (f j) = ∏ j, ∑ a, φ j a := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun j a => φ j a), Fintype.piFinset_univ]

theorem solution {n k : ℕ+} (t : ℕ+) (F : Set (Grid n k → Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (hA : IsAntichain (· ≤ ·) (possibleAnswers F))
    (Γ₀ : Matrix F F ℝ) (lam δ : ℝ) (hδ : 0 < δ)
    (hΓ₀ : NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀)
    (hw : SpectralWitness (fun f : F => f.val) Γ₀ lam δ)
    (v : EuclideanSpace ℝ F) (hvnonneg : ∀ f, 0 ≤ v f) (hvunit : ‖v‖ = 1)
    (hveigen : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀ v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ • v) :
    (t : ℝ) * lam ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v)‖ := by
  set N := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ with hN
  have hlam : lam ≤ N := hw.1
  -- basic identities for v
  have hvv : ∑ a, v a * v a = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [hvunit] at h
    simp only [one_pow] at h
    rw [h]; exact Finset.sum_congr rfl fun a _ => by ring
  have hvΓv : ∑ a, ∑ b, v a * Γ₀ a b * v b = N := by
    have h := Matrix.inner_toEuclideanCLM Γ₀ v v
    rw [hveigen, real_inner_smul_right, real_inner_self_eq_norm_sq, hvunit] at h
    simp only [one_pow, mul_one] at h
    rw [h]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- the tensor vector
  let u : EuclideanSpace ℝ (Fin (t : ℕ) → F) := WithLp.toLp 2 (fun f => ∏ j, v (f j))
  have hu : ‖u‖ = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq u
    have h2 : ∑ f, (u f) ^ 2 = 1 := by
      simp only [u]
      have : ∀ f : Fin (t : ℕ) → F, (∏ j, v (f j)) ^ 2 = ∏ j, v (f j) * v (f j) := by
        intro f; rw [sq, ← Finset.prod_mul_distrib]
      simp only [this]
      rw [C35_sum_prod (fun _ a => v a * v a)]
      simp [hvv]
    rw [h2] at h
    have := norm_nonneg u
    nlinarith
  -- quadratic form of each tensor term
  have hterm : ∀ i : Fin (t : ℕ),
      ∑ f, ∑ g, u f * tensorTerm t Γ₀ v i f g * u g = N := by
    intro i
    have hfac : ∀ f g : Fin (t : ℕ) → F, u f * tensorTerm t Γ₀ v i f g * u g =
        ∏ j, (v (f j) * (if j < i then (if f j = g j then (1:ℝ) else 0)
          else if j = i then Γ₀ (f j) (g j)
          else perronProjection v (f j) (g j)) * v (g j)) := by
      intro f g
      simp only [u, tensorTerm, Finset.prod_mul_distrib]
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    simp only [hfac]
    rw [C35_double_sum_prod (fun j a b => v a * (if j < i then (if a = b then (1:ℝ) else 0)
          else if j = i then Γ₀ a b else perronProjection v a b) * v b)]
    have hj : ∀ j : Fin (t : ℕ), (∑ a, ∑ b, v a * (if j < i then (if a = b then (1:ℝ) else 0)
          else if j = i then Γ₀ a b else perronProjection v a b) * v b) =
          if j = i then N else 1 := by
      intro j
      by_cases h1 : j < i
      · have : j ≠ i := ne_of_lt h1
        simp only [h1, if_true, this, if_false, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        simp [Finset.sum_ite_eq, hvv]
      · by_cases h2 : j = i
        · subst h2
          simp only [lt_irrefl, if_false, if_true]
          exact hvΓv
        · simp only [h1, if_false, h2, perronProjection]
          have : ∀ a b : F, v a * (v a * v b) * v b = (v a * v a) * (v b * v b) := by
            intro a b; ring
          simp only [this, ← Finset.mul_sum, ← Finset.sum_mul, hvv, mul_one]
    simp only [hj]
    rw [Finset.prod_ite_eq']
    simp
  -- quadratic form of the sum
  have hquad : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v) u⟫ = (t : ℝ) * N := by
    rw [Matrix.inner_toEuclideanCLM]
    have : u.ofLp ⬝ᵥ tensorAdversary t Γ₀ v *ᵥ u =
        ∑ i, ∑ f, ∑ g, u f * tensorTerm t Γ₀ v i f g * u g := by
      simp only [dotProduct, Matrix.mulVec, tensorAdversary, Matrix.sum_apply, Finset.mul_sum,
        Finset.sum_mul]
      calc _ = ∑ f, ∑ i : Fin (t : ℕ), ∑ g, u f * tensorTerm t Γ₀ v i f g * u g :=
            Finset.sum_congr rfl fun f _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring
        _ = _ := Finset.sum_comm
    rw [this]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v) u⟫ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v)‖ := by
    calc _ ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v) u‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by rw [hu]; ring
  rw [hquad] at hle
  have ht : (0 : ℝ) ≤ (t : ℝ) := by positivity
  nlinarith
