-- Prove2me | solution 1 for DualMirrorAlloc.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:36:36.15787+00:00
-- url     : https://prove2.me/submissions/3f08d406-08f5-4853-9da0-c21c709e5f8d

import Mathlib
import Definitions.hex_a2.hex_74.Def_DualMirrorAlloc_Bregman

open DualMirrorAlloc Filter Topology

private lemma fderivWithin_bregman_optimality {m : ℕ} {D : Set (Fin m → ℝ)} (hD : Convex ℝ D)
    {h : (Fin m → ℝ) → ℝ} {η : ℝ} (hη : 0 < η)
    {g x y ν : Fin m → ℝ} (hx : x ∈ D) (hν : ν ∈ D)
    (hdiffx : DifferentiableWithinAt ℝ h D x)
    (hmin : ∀ z ∈ D, g ⬝ᵥ x + bregman D h x y / η ≤ g ⬝ᵥ z + bregman D h z y / η) :
    0 ≤ g ⬝ᵥ (ν - x) + (fderivWithin ℝ h D x (ν - x) - fderivWithin ℝ h D y (ν - x)) / η := by
  let γ : ℝ → Fin m → ℝ := fun s => x + s • (ν - x)
  let ψ : ℝ → ℝ := fun s => g ⬝ᵥ γ s + bregman D h (γ s) y / η
  have hmaps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) D := by
    intro s hs
    have hγeq : γ s = (1 - s) • x + s • ν := by
      ext j
      simp [γ]
      ring
    rw [hγeq]
    exact hD hx hν (by linarith [hs.2]) hs.1 (by ring)
  have hγderiv : HasDerivWithinAt γ (ν - x) (Set.Icc (0 : ℝ) 1) 0 := by
    have h1 : HasDerivAt γ (ν - x) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (ν - x)).const_add x
    exact h1.hasDerivWithinAt
  have hγ0 : γ 0 = x := by simp [γ]
  have hhderiv : HasDerivWithinAt (fun s => h (γ s))
      (fderivWithin ℝ h D x (ν - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    have hfx : HasFDerivWithinAt h (fderivWithin ℝ h D x) D (γ 0) := by
      simpa [hγ0] using hdiffx.hasFDerivWithinAt
    exact hfx.comp_hasDerivWithinAt (0 : ℝ) hγderiv hmaps
  have hlin1 : HasDerivWithinAt (fun s : ℝ => g ⬝ᵥ γ s) (g ⬝ᵥ (ν - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    have heq : (fun s : ℝ => g ⬝ᵥ γ s) = (fun s : ℝ => g ⬝ᵥ x + s * (g ⬝ᵥ (ν - x))) := by
      funext s
      simp [γ, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ => g ⬝ᵥ x + s * (g ⬝ᵥ (ν - x))) (g ⬝ᵥ (ν - x)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g ⬝ᵥ (ν - x))).const_add (g ⬝ᵥ x)
    exact h1.hasDerivWithinAt
  have hlin2 : HasDerivWithinAt (fun s : ℝ => fderivWithin ℝ h D y (γ s - y))
      (fderivWithin ℝ h D y (ν - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    have heq : (fun s : ℝ => fderivWithin ℝ h D y (γ s - y)) =
        (fun s : ℝ => fderivWithin ℝ h D y (x - y) + s * fderivWithin ℝ h D y (ν - x)) := by
      funext s
      have hsub : γ s - y = (x - y) + s • (ν - x) := by
        ext j; simp [γ]; ring
      rw [hsub, map_add, map_smul, smul_eq_mul]
    rw [heq]
    have h1 : HasDerivAt
        (fun s : ℝ => fderivWithin ℝ h D y (x - y) + s * fderivWithin ℝ h D y (ν - x))
        (fderivWithin ℝ h D y (ν - x)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (fderivWithin ℝ h D y (ν - x))).const_add
        (fderivWithin ℝ h D y (x - y))
    exact h1.hasDerivWithinAt
  have hψderiv : HasDerivWithinAt ψ
      (g ⬝ᵥ (ν - x) + (fderivWithin ℝ h D x (ν - x) - fderivWithin ℝ h D y (ν - x)) / η)
      (Set.Icc (0 : ℝ) 1) 0 := by
    have hbreg : HasDerivWithinAt (fun s => bregman D h (γ s) y / η)
        ((fderivWithin ℝ h D x (ν - x) - fderivWithin ℝ h D y (ν - x)) / η)
        (Set.Icc (0 : ℝ) 1) 0 :=
      ((hhderiv.sub_const (h y)).sub hlin2).div_const η
    exact hlin1.add hbreg
  have htend := (hasDerivWithinAt_iff_tendsto_slope).mp hψderiv
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ) :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact ⟨⟨le_of_lt hs.1, hs.2⟩, ne_of_gt hs.1⟩))
  have hne : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot :=
    Filter.NeBot.mono inferInstance hle
  have hnonneg : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] (0 : ℝ), 0 ≤ slope ψ 0 s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
    have hψle : ψ 0 ≤ ψ s := by
      simpa [ψ, hγ0] using hmin (γ s) (hmaps hs.1)
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hψle) (by linarith)
  exact ge_of_tendsto htend hnonneg

theorem solution {m : ℕ} (D : Set (Fin m → ℝ)) (hD : Convex ℝ D)
    (h : (Fin m → ℝ) → ℝ) (σ : ℝ) (hσ : 0 < σ) (hsc : IsStronglyConvexL1 D h σ)
    (η : ℝ) (hη : 0 < η) (G : ℝ)
    (w : ℕ → (Fin m → ℝ) → ℝ) (hw : ∀ t, ConvexOn ℝ D (w t))
    (mu g : ℕ → Fin m → ℝ) (hmuD : ∀ t, mu t ∈ D)
    (hg : ∀ t, ∀ ν ∈ D, w t (mu t) + g t ⬝ᵥ (ν - mu t) ≤ w t ν)
    (hG : ∀ t, ∀ j, |g t j| ≤ G)
    (T : ℕ)
    (hdiff : ∀ t ∈ Finset.Icc 1 (T + 1), DifferentiableWithinAt ℝ h D (mu t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ν ∈ D,
      g t ⬝ᵥ mu (t + 1) + bregman D h (mu (t + 1)) (mu t) / η ≤ g t ⬝ᵥ ν + bregman D h ν (mu t) / η) :
    ∀ ν ∈ D, ∑ t ∈ Finset.Icc 1 T, (w t (mu t) - w t ν) ≤
      G ^ 2 * η / (2 * σ) * T + bregman D h ν (mu 1) / η := by
  intro ν hν
  have hstep_bound : ∀ t ∈ Finset.Icc 1 T,
      w t (mu t) - w t ν ≤
        G ^ 2 * η / (2 * σ) +
          (bregman D h ν (mu t) - bregman D h ν (mu (t + 1))) / η := by
    intro t ht
    have ht1 : t ∈ Finset.Icc 1 (T + 1) := by
      simp only [Finset.mem_Icc] at ht ⊢; omega
    have ht2 : t + 1 ∈ Finset.Icc 1 (T + 1) := by
      simp only [Finset.mem_Icc] at ht ⊢; omega
    have hopt := fderivWithin_bregman_optimality hD hη (hmuD (t + 1)) hν (hdiff (t + 1) ht2)
      (hstep t ht)
    have h3pt : bregman D h ν (mu t) - bregman D h ν (mu (t + 1)) - bregman D h (mu (t + 1)) (mu t) =
        fderivWithin ℝ h D (mu (t + 1)) (ν - mu (t + 1)) -
          fderivWithin ℝ h D (mu t) (ν - mu (t + 1)) := by
      have hsub : (ν - mu t) - (mu (t + 1) - mu t) = ν - mu (t + 1) := by
        ext j; simp
      unfold bregman
      have hmap : fderivWithin ℝ h D (mu t) (ν - mu t) -
          fderivWithin ℝ h D (mu t) (mu (t + 1) - mu t) =
          fderivWithin ℝ h D (mu t) (ν - mu (t + 1)) := by
        rw [← map_sub, hsub]
      linarith
    have hsubg : w t (mu t) - w t ν ≤ g t ⬝ᵥ (mu t - ν) := by
      have h1 := hg t ν hν
      have hneg : g t ⬝ᵥ (ν - mu t) = -(g t ⬝ᵥ (mu t - ν)) := by
        rw [← dotProduct_neg, neg_sub]
      linarith
    have hsplit : g t ⬝ᵥ (mu t - ν) = g t ⬝ᵥ (mu t - mu (t + 1)) - g t ⬝ᵥ (ν - mu (t + 1)) := by
      have h1 : mu t - ν = (mu t - mu (t + 1)) - (ν - mu (t + 1)) := by
        ext j; simp
      rw [h1, dotProduct_sub]
    have hholder : g t ⬝ᵥ (mu t - mu (t + 1)) ≤ G * l1norm (mu (t + 1) - mu t) := by
      unfold dotProduct l1norm
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        g t j * (mu t j - mu (t + 1) j)
            ≤ |g t j * (mu t j - mu (t + 1) j)| := le_abs_self _
        _ = |g t j| * |mu t j - mu (t + 1) j| := abs_mul _ _
        _ = |g t j| * |mu (t + 1) j - mu t j| := by rw [abs_sub_comm]
        _ ≤ G * |mu (t + 1) j - mu t j| :=
            mul_le_mul_of_nonneg_right (hG t j) (abs_nonneg _)
    have hsc_step : σ / 2 * (l1norm (mu (t + 1) - mu t)) ^ 2 ≤ bregman D h (mu (t + 1)) (mu t) := by
      have h1 := hsc (mu (t + 1)) (hmuD (t + 1)) (mu t) (hmuD t) (hdiff t ht1)
      unfold bregman
      linarith
    have hquad : G * l1norm (mu (t + 1) - mu t) -
        (σ / 2 * (l1norm (mu (t + 1) - mu t)) ^ 2) / η ≤ G ^ 2 * η / (2 * σ) := by
      set u := l1norm (mu (t + 1) - mu t)
      have hsq : 0 ≤ σ / (2 * η) * (u - G * η / σ) ^ 2 :=
        mul_nonneg (div_nonneg (le_of_lt hσ) (by linarith)) (sq_nonneg _)
      have hσne : σ ≠ 0 := ne_of_gt hσ
      have hηne : η ≠ 0 := ne_of_gt hη
      have halg : G ^ 2 * η / (2 * σ) - (G * u - (σ / 2 * u ^ 2) / η) =
          σ / (2 * η) * (u - G * η / σ) ^ 2 := by
        field_simp [hσne, hηne]
        ring
      linarith
    have hdiv_sc : (σ / 2 * (l1norm (mu (t + 1) - mu t)) ^ 2) / η ≤
        bregman D h (mu (t + 1)) (mu t) / η :=
      div_le_div_of_nonneg_right hsc_step (le_of_lt hη)
    have hopt' : -(g t ⬝ᵥ (ν - mu (t + 1))) ≤
        (bregman D h ν (mu t) - bregman D h ν (mu (t + 1)) -
          bregman D h (mu (t + 1)) (mu t)) / η := by
      rw [← h3pt] at hopt
      linarith
    have hsplit_div : (bregman D h ν (mu t) - bregman D h ν (mu (t + 1)) -
        bregman D h (mu (t + 1)) (mu t)) / η =
        (bregman D h ν (mu t) - bregman D h ν (mu (t + 1))) / η -
          bregman D h (mu (t + 1)) (mu t) / η := by
      rw [sub_div]
    linarith
  have hsum := Finset.sum_le_sum hstep_bound
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have htelesc : ∀ n : ℕ,
      ∑ t ∈ Finset.Icc 1 n, (bregman D h ν (mu t) - bregman D h ν (mu (t + 1))) / η =
        (bregman D h ν (mu 1) - bregman D h ν (mu (n + 1))) / η := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
        simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      ring
  rw [htelesc T] at hsum
  have hT1 : T + 1 ∈ Finset.Icc 1 (T + 1) := by simp
  have hbreg_nonneg : 0 ≤ bregman D h ν (mu (T + 1)) := by
    have h1 := hsc ν hν (mu (T + 1)) (hmuD (T + 1)) (hdiff (T + 1) hT1)
    have h2 : 0 ≤ σ / 2 * (l1norm (ν - mu (T + 1))) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    unfold bregman
    linarith
  have hdiv_le : (bregman D h ν (mu 1) - bregman D h ν (mu (T + 1))) / η ≤
      bregman D h ν (mu 1) / η :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hη)
  have hmul_comm : (T : ℝ) * (G ^ 2 * η / (2 * σ)) = G ^ 2 * η / (2 * σ) * T := by ring
  linarith
