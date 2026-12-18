-- Prove2me | solution 1 for QuantumSepPoly.Frobenius.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:26:51.43682+00:00
-- url     : https://prove2.me/submissions/3c8f3d3d-c381-4c3b-8d3c-66984e5d155d

import Definitions.hex_0c.hex_7b.Def_QuantumSepPoly_Frobenius_DiskNet
import Theorems.hex_c9.hex_49.Thm_QuantumSepPoly_Frobenius_lemma_4_1
import Theorems.hex_1e.hex_aa.Thm_QuantumSepPoly_Frobenius_lemma_4_3
import Theorems.hex_4b.hex_8b.Thm_QuantumSepPoly_Frobenius_claim_4_5
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace A8L44

open QuantumSepPoly.Frobenius

lemma vecSq_nonneg {d : ℕ} (x : Vec d) : 0 ≤ vecSq x := by
  unfold vecSq
  positivity

lemma vecSq_normalize {d : ℕ} (hd : 0 < d) (x : Vec d) :
    vecSq (QuantumSepPoly.Frobenius.normalize x) = 1 := by
  unfold QuantumSepPoly.Frobenius.normalize
  split_ifs with h
  · unfold vecSq firstVector
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h' => hb (Fin.ext h')
      simp [this]
    · simp
  · unfold vecSq
    have hpos : 0 < vecSq x := lt_of_le_of_ne (vecSq_nonneg x) (Ne.symm h)
    have hn : (vecNorm x) ^ 2 = vecSq x := by
      unfold vecNorm
      rw [Real.sq_sqrt (vecSq_nonneg x)]
    have hn0 : vecNorm x ≠ 0 := by
      intro h0
      rw [h0] at hn
      simp at hn
      linarith
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    rw [← Finset.sum_div, hn]
    unfold vecSq at hpos ⊢
    field_simp

lemma vecSq_normalizeSqrt {d : ℕ} (hd : 0 < d) (x : Vec d) : vecSq (normalizeSqrt x) = d := by
  unfold normalizeSqrt
  have h := vecSq_normalize hd x
  unfold vecSq at h ⊢
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, h, mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma coord_le {d : ℕ} (x : Vec d) (hx : vecSq x = d) (i : Fin d) : ‖x i‖ ≤ Real.sqrt d := by
  apply Real.le_sqrt_of_sq_le
  rw [← hx]
  unfold vecSq
  exact Finset.single_le_sum (f := fun a => ‖x a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ i)

lemma Q_bound {d : ℕ} (M : Bip d) : ∃ B : ℝ, ∀ x y : Vec d, vecSq x = d → vecSq y = d →
    Q M x y ≤ B := by
  refine ⟨(∑ i, ∑ j, (d : ℝ) * ‖M i j‖ * d) / (d : ℝ) ^ 2, ?_⟩
  intro x y hx hy
  unfold Q
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold productValue
  have ht : ∀ i, ‖tensorVec x y i‖ ≤ d := by
    intro i
    unfold tensorVec
    rw [norm_mul]
    have h1 := coord_le x hx i.1
    have h2 := coord_le y hy i.2
    calc ‖x i.1‖ * ‖y i.2‖ ≤ Real.sqrt d * Real.sqrt d :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (∑ i, ∑ j, star (tensorVec x y i) * M i j * tensorVec x y j).re
      ≤ ‖∑ i, ∑ j, star (tensorVec x y i) * M i j * tensorVec x y j‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖star (tensorVec x y i) * M i j * tensorVec x y j‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, (d : ℝ) * ‖M i j‖ * d := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (ht i) (norm_nonneg _)) (ht j) (norm_nonneg _)
          (by positivity)

lemma sphere_bdd {d : ℕ} (M : Bip d) :
    BddAbove {v | ∃ x y : Vec d, vecSq x = d ∧ vecSq y = d ∧ v = Q M x y} := by
  obtain ⟨B, hB⟩ := Q_bound M
  exact ⟨B, by rintro v ⟨x, y, hx, hy, rfl⟩; exact hB x y hx hy⟩

lemma disc_bdd {d : ℕ} (M : Bip d) (lam : ℝ) (E : Finset ℂ) :
    BddAbove {v | ∃ x y : Vec d, (∀ i, x i ∈ E) ∧ (∀ i, y i ∈ E) ∧ v = penalty M lam x y} := by
  classical
  apply Set.Finite.bddAbove
  apply Set.Finite.subset ((Set.toFinite ((Fintype.piFinset (fun _ : Fin d => E) ×ˢ
    Fintype.piFinset (fun _ : Fin d => E) : Finset (Vec d × Vec d)) : Set (Vec d × Vec d))).image
    (fun p => penalty M lam p.1 p.2))
  rintro v ⟨x, y, hx, hy, rfl⟩
  refine ⟨(x, y), ?_, rfl⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset]
  exact ⟨hx, hy⟩

end A8L44


open QuantumSepPoly.Frobenius A8L44 in
/-- Lemma 4.4, p.17. Every finite disk net is covered, not just a selected mesh. -/
theorem solution : ∃ (C : ℝ) (k : ℕ), 0 < C ∧
  ∀ γ η : ℝ, 0 ≤ γ → 0 < η → η < 1 →
    0 < discKappa γ η ∧ 0 < discLambda γ η ∧ 0 < discEpsilon γ η ∧
    discKappa γ η ≤ C*(1+γ+1/η)^k ∧ discLambda γ η ≤ C*(1+γ+1/η)^k ∧
    1/discEpsilon γ η ≤ C*(1+γ+1/η)^k ∧ discDelta γ η ≤ C*(1+γ+1/η)^k ∧
    ∀ (d : ℕ), 0 < d → discDelta γ η ≤ d → ∀ (M : Bip d), FlatInput M γ →
      ∀ E : Finset ℂ, IsDiskNet E (discKappa γ η) (discEpsilon γ η) →
        |sphereValue M - discreteValue M (discLambda γ η) E| ≤ η := by
  obtain ⟨C₁, k₁, hC₁, h41⟩ := lemma_4_1
  set c : ℝ := max 1 (C₁ * 4 ^ k₁) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  refine ⟨16 * c ^ 3 + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1) + (2 + c ^ 4) + c, 4 + 7 * k₁,
    by positivity, ?_⟩
  intro γ η hγ hη hη1
  have hη4 : 0 < η / 4 := by linarith
  have hη41 : η / 4 < 1 := by linarith
  obtain ⟨hκb, hΔb, hmain⟩ := h41 γ (η / 4) hγ hη4 hη41
  set κ := discKappa γ η with hκdef
  set lam := discLambda γ η with hlamdef
  set ε := discEpsilon γ η with hεdef
  set B : ℝ := 1 + γ + 1 / η with hBdef
  have hinvη : 0 < 1 / η := by positivity
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith
  have hB0 : 0 < B := by linarith
  have hγB : γ ≤ B := by rw [hBdef]; linarith
  have hηB : 1 / η ≤ B := by rw [hBdef]; linarith
  -- positivity of the parameters
  have hσ1 : 1 ≤ sigmaParam γ (η / 4) := le_max_left _ _
  have hκeq : κ = Real.sqrt 2 * (sigmaParam γ (η / 4) + 1) := rfl
  have hs2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hκ1 : 1 ≤ κ := by
    rw [hκeq]
    nlinarith
  have hκpos : 0 < κ := by linarith
  have hlam1 : 1 ≤ lam := by
    rw [hlamdef]
    unfold discLambda
    have : 0 ≤ (γ ^ 2 + γ ^ 2 * discKappa γ η ^ 4) / η := by positivity
    linarith
  have hlampos : 0 < lam := by linarith
  have hden : 0 < 16 * γ * κ ^ 3 + 32 * lam * κ * (κ ^ 2 + 1) := by positivity
  have hεeq : ε = η / (16 * γ * κ ^ 3 + 32 * lam * κ * (κ ^ 2 + 1)) := rfl
  have hεpos : 0 < ε := by rw [hεeq]; positivity
  -- polynomial bounds
  have h4B : 1 + γ + 1 / (η / 4) ≤ 4 * B := by
    rw [hBdef]
    have : 1 / (η / 4) = 4 * (1 / η) := by field_simp
    rw [this]
    linarith
  have hpowk : ∀ a : ℕ, a ≤ 4 + 7 * k₁ → B ^ a ≤ B ^ (4 + 7 * k₁) := fun a ha =>
    pow_le_pow_right₀ hB1 ha
  have hκc : κ ≤ c * B ^ k₁ := by
    have h1 : (1 + γ + 1 / (η / 4)) ^ k₁ ≤ (4 * B) ^ k₁ :=
      pow_le_pow_left₀ (by positivity) h4B _
    calc κ = kappaParam γ (η / 4) := rfl
      _ ≤ C₁ * (1 + γ + 1 / (η / 4)) ^ k₁ := hκb
      _ ≤ C₁ * (4 * B) ^ k₁ := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = (C₁ * 4 ^ k₁) * B ^ k₁ := by rw [mul_pow]; ring
      _ ≤ c * B ^ k₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hΔc : discDelta γ η ≤ c * B ^ k₁ := by
    have h1 : (1 + γ + 1 / (η / 4)) ^ k₁ ≤ (4 * B) ^ k₁ :=
      pow_le_pow_left₀ (by positivity) h4B _
    calc discDelta γ η = deltaParam γ (η / 4) := rfl
      _ ≤ C₁ * (1 + γ + 1 / (η / 4)) ^ k₁ := hΔb
      _ ≤ C₁ * (4 * B) ^ k₁ := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = (C₁ * 4 ^ k₁) * B ^ k₁ := by rw [mul_pow]; ring
      _ ≤ c * B ^ k₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  set Cf := 16 * c ^ 3 + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1) + (2 + c ^ 4) + c with hCf
  have hBk1 : B ^ k₁ ≤ B ^ (4 + 7 * k₁) := hpowk k₁ (by omega)
  have hBk0 : 1 ≤ B ^ k₁ := one_le_pow₀ hB1
  have hCfpos1 : 0 ≤ 16 * c ^ 3 := by positivity
  have hCfpos2 : 0 ≤ 32 * (2 + c ^ 4) * c * (c ^ 2 + 1) := by positivity
  have hCfpos3 : 0 ≤ 2 + c ^ 4 := by positivity
  have hcCf : c ≤ Cf := by rw [hCf]; linarith
  have hκ4 : κ ^ 4 ≤ c ^ 4 * B ^ (4 * k₁) := by
    rw [pow_mul', ← mul_pow]
    exact pow_le_pow_left₀ hκpos.le hκc 4
  have hlamB : lam ≤ (2 + c ^ 4) * B ^ (3 + 4 * k₁) := by
    rw [hlamdef]
    unfold discLambda
    rw [← hκdef]
    have hB3 : 1 ≤ B ^ (3 + 4 * k₁) := one_le_pow₀ hB1
    have e1 : (γ ^ 2 + γ ^ 2 * κ ^ 4) / η = γ ^ 2 * (1 + κ ^ 4) * (1 / η) := by ring
    have hγ2 : γ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hγ hγB 2
    have h1 : γ ^ 2 * (1 + κ ^ 4) * (1 / η) ≤ B ^ 2 * (1 + c ^ 4 * B ^ (4 * k₁)) * B := by
      apply mul_le_mul (mul_le_mul hγ2 (by linarith) (by positivity) (by positivity)) hηB
        hinvη.le (by positivity)
    have h2 : B ^ 2 * (1 + c ^ 4 * B ^ (4 * k₁)) * B = B ^ 3 + c ^ 4 * B ^ (3 + 4 * k₁) := by
      ring
    have h3 : B ^ 3 ≤ B ^ (3 + 4 * k₁) := pow_le_pow_right₀ hB1 (by omega)
    rw [e1]
    rw [h2] at h1
    have e2 : (2 + c ^ 4) * B ^ (3 + 4 * k₁) = 2 * B ^ (3 + 4 * k₁) + c ^ 4 * B ^ (3 + 4 * k₁) := by
      ring
    linarith
  have hlamC : lam ≤ Cf * B ^ (4 + 7 * k₁) := by
    have h1 : B ^ (3 + 4 * k₁) ≤ B ^ (4 + 7 * k₁) := hpowk _ (by omega)
    have h2 : (2 + c ^ 4) ≤ Cf := by rw [hCf]; linarith
    calc lam ≤ (2 + c ^ 4) * B ^ (3 + 4 * k₁) := hlamB
      _ ≤ Cf * B ^ (4 + 7 * k₁) := mul_le_mul h2 h1 (by positivity) (by positivity)
  have hepsC : 1 / ε ≤ Cf * B ^ (4 + 7 * k₁) := by
    rw [hεeq, one_div_div]
    have hκ3 : κ ^ 3 ≤ c ^ 3 * B ^ (3 * k₁) := by
      rw [pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ hκpos.le hκc 3
    have hκ2 : κ ^ 2 + 1 ≤ (c ^ 2 + 1) * B ^ (2 * k₁) := by
      have : κ ^ 2 ≤ c ^ 2 * B ^ (2 * k₁) := by
        rw [pow_mul', ← mul_pow]
        exact pow_le_pow_left₀ hκpos.le hκc 2
      have h1 : 1 ≤ B ^ (2 * k₁) := one_le_pow₀ hB1
      have e : (c ^ 2 + 1) * B ^ (2 * k₁) = c ^ 2 * B ^ (2 * k₁) + B ^ (2 * k₁) := by ring
      linarith
    have t1 : 16 * γ * κ ^ 3 ≤ 16 * c ^ 3 * B ^ (1 + 3 * k₁) := by
      have := mul_le_mul hγB hκ3 (by positivity) hB0.le
      calc 16 * γ * κ ^ 3 = 16 * (γ * κ ^ 3) := by ring
        _ ≤ 16 * (B * (c ^ 3 * B ^ (3 * k₁))) := by linarith
        _ = 16 * c ^ 3 * B ^ (1 + 3 * k₁) := by ring
    have t2 : 32 * lam * κ * (κ ^ 2 + 1) ≤
        32 * (2 + c ^ 4) * c * (c ^ 2 + 1) * B ^ (3 + 7 * k₁) := by
      have hlk : lam * κ ≤ ((2 + c ^ 4) * B ^ (3 + 4 * k₁)) * (c * B ^ k₁) :=
        mul_le_mul hlamB hκc hκpos.le (by positivity)
      have hlk2 : lam * κ * (κ ^ 2 + 1) ≤
          ((2 + c ^ 4) * B ^ (3 + 4 * k₁)) * (c * B ^ k₁) * ((c ^ 2 + 1) * B ^ (2 * k₁)) :=
        mul_le_mul hlk hκ2 (by positivity) (by positivity)
      have e : ((2 + c ^ 4) * B ^ (3 + 4 * k₁)) * (c * B ^ k₁) * ((c ^ 2 + 1) * B ^ (2 * k₁)) =
          (2 + c ^ 4) * c * (c ^ 2 + 1) * B ^ (3 + 7 * k₁) := by ring
      rw [e] at hlk2
      have e2 : 32 * lam * κ * (κ ^ 2 + 1) = 32 * (lam * κ * (κ ^ 2 + 1)) := by ring
      have e3 : 32 * (2 + c ^ 4) * c * (c ^ 2 + 1) * B ^ (3 + 7 * k₁) =
          32 * ((2 + c ^ 4) * c * (c ^ 2 + 1) * B ^ (3 + 7 * k₁)) := by ring
      rw [e2, e3]
      linarith
    have hnum : 16 * γ * κ ^ 3 + 32 * lam * κ * (κ ^ 2 + 1) ≤
        (16 * c ^ 3 + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1)) * B ^ (3 + 7 * k₁) := by
      have : B ^ (1 + 3 * k₁) ≤ B ^ (3 + 7 * k₁) := pow_le_pow_right₀ hB1 (by omega)
      have h16 : 16 * c ^ 3 * B ^ (1 + 3 * k₁) ≤ 16 * c ^ 3 * B ^ (3 + 7 * k₁) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      have e : (16 * c ^ 3 + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1)) * B ^ (3 + 7 * k₁) =
          16 * c ^ 3 * B ^ (3 + 7 * k₁) + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1) * B ^ (3 + 7 * k₁) := by
        ring
      linarith
    calc (16 * γ * κ ^ 3 + 32 * lam * κ * (κ ^ 2 + 1)) / η
        = (16 * γ * κ ^ 3 + 32 * lam * κ * (κ ^ 2 + 1)) * (1 / η) := by ring
      _ ≤ ((16 * c ^ 3 + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1)) * B ^ (3 + 7 * k₁)) * B :=
          mul_le_mul hnum hηB hinvη.le (by positivity)
      _ = (16 * c ^ 3 + 32 * (2 + c ^ 4) * c * (c ^ 2 + 1)) * B ^ (4 + 7 * k₁) := by ring
      _ ≤ Cf * B ^ (4 + 7 * k₁) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hCf]; linarith
  refine ⟨hκpos, hlampos, hεpos, ?_, hlamC, hepsC, ?_, ?_⟩
  · calc κ ≤ c * B ^ k₁ := hκc
      _ ≤ Cf * B ^ (4 + 7 * k₁) := mul_le_mul hcCf hBk1 (by positivity) (by positivity)
  · calc discDelta γ η ≤ c * B ^ k₁ := hΔc
      _ ≤ Cf * B ^ (4 + 7 * k₁) := mul_le_mul hcCf hBk1 (by positivity) (by positivity)
  intro d hd hΔ M hM E hE
  obtain ⟨w0, hw0E, _⟩ := hE.2 0 (by simp [hκpos.le])
  -- (i) the discrete value is at most the sphere value plus η/4
  have hdisc : discreteValue M lam E ≤ sphereValue M + η / 4 := by
    unfold discreteValue
    apply csSup_le
    · exact ⟨_, fun _ => w0, fun _ => w0, fun _ => hw0E, fun _ => hw0E, rfl⟩
    · rintro v ⟨x, y, hx, hy, rfl⟩
      have h45 := claim_4_5 d hd M γ κ ε lam hM hεpos hlampos E hE x y hx hy
      have hle : Q M (normalizeSqrt x) (normalizeSqrt y) ≤ sphereValue M := by
        unfold sphereValue
        apply le_csSup (sphere_bdd M)
        exact ⟨_, _, vecSq_normalizeSqrt hd x, vecSq_normalizeSqrt hd y, rfl⟩
      have hG : 0 ≤ γ ^ 2 + γ ^ 2 * κ ^ 4 := by positivity
      have hηlam : η * lam = η + (γ ^ 2 + γ ^ 2 * κ ^ 4) := by
        rw [hlamdef]
        unfold discLambda
        rw [← hκdef]
        field_simp
      have hsmall : (γ ^ 2 + γ ^ 2 * κ ^ 4) / (4 * lam) ≤ η / 4 := by
        rw [div_le_iff₀ (by positivity)]
        calc γ ^ 2 + γ ^ 2 * κ ^ 4 ≤ η + (γ ^ 2 + γ ^ 2 * κ ^ 4) := by linarith
          _ = η * lam := hηlam.symm
          _ = η / 4 * (4 * lam) := by ring
      linarith
  -- (ii) bounded-amplitude vectors are approximated on the net
  have hbs : boundedSphereValue M κ ≤ discreteValue M lam E + η / 4 := by
    unfold boundedSphereValue
    apply csSup_le
    · refine ⟨_, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, rfl⟩
      · unfold vecSq; simp
      · unfold vecSq; simp
      · intro i; simp [hκ1]
      · intro i; simp [hκ1]
    · rintro v ⟨x, y, hx, hy, hxa, hya, rfl⟩
      choose w hwE hw using fun i => hE.2 (x i) (hxa i)
      choose z hzE hz using fun i => hE.2 (y i) (hya i)
      have hwa : AmplitudeBound κ w := fun i => hE.1 _ (hwE i)
      have hza : AmplitudeBound κ z := fun i => hE.1 _ (hzE i)
      have h43 := lemma_4_3 d hd M γ κ ε lam hM hεpos hlampos w x y z hwa hxa hya hza hw hz
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hpen : penalty M lam x y = Q M x y := by
        unfold penalty
        rw [hx, hy, div_self hd0]
        ring
      have hpw : penalty M lam w z ≤ discreteValue M lam E := by
        unfold discreteValue
        exact le_csSup (disc_bdd M lam E) ⟨w, z, hwE, hzE, rfl⟩
      have hconst : 4 * γ * κ ^ 3 * ε + 8 * lam * κ * (κ ^ 2 + 1) * ε = η / 4 := by
        rw [hεeq]
        field_simp
        ring
      rw [← hpen]
      have := (abs_le.mp h43).2
      linarith
  have hsph : sphereValue M ≤ boundedSphereValue M κ + η / 4 := hmain d hd hΔ M hM
  rw [abs_le]
  constructor <;> linarith
