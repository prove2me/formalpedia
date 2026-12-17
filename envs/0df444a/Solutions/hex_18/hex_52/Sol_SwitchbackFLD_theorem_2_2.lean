-- Prove2me | solution 2 for SwitchbackFLD.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:07:06.521766+00:00
-- url     : https://prove2.me/submissions/fd44b7e0-fbfe-41a5-a987-9eb00c6bf4ce

import Theorems.hex_f7.hex_b2.Thm_SwitchbackFLD_same_day_fixed_price_mean
open SwitchbackFLD Filter Topology MeasureTheory

private theorem Nbound {K : ℕ} (S q : Fin (K+1) → ℝ) (d V : ℝ) (P : Population)
    (hP : IsModel V P) (i : Fin (K+1)) (hq : 0 < q i) (T : ℕ) (ι : ℕ → Fin (K+1)) :
    |Nagg S q d P T ι i| ≤ 1/q i := by
  have hb (t) (ht : t ∈ Finset.Icc 1 T) : sameDaySales S q d P ι t ≤ 1 := by
    have ha := hP.2.2.2.2.2.1 t (Finset.mem_Icc.mp ht).1
    have h := ENNReal.toReal_mono (ne_of_eq_of_ne ha ENNReal.one_ne_top) (measure_mono
      (show {ω | P.arr ω=t ∧ BuysAt S q d P ι ω t} ⊆ {ω | P.arr ω=t} from fun _ h => h.1))
    simpa [ha,sameDaySales] using h
  unfold Nagg agg
  have hpos (t) : 0 ≤ sameDaySales S q d P ι t := ENNReal.toReal_nonneg
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (hpos t) (by split_ifs <;> norm_num)))]
  rcases eq_or_ne T 0 with rfl|ht
  · simp [hq.le]
  have hn : 0 < (T:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  calc
    _ ≤ 1/(q i*T) * ∑ _t ∈ Finset.Icc 1 T, (1:ℝ) := by
      gcongr with t ht'
      split_ifs <;> simp [hb t ht']
    _ = _ := by simp; field_simp

private theorem weights {K T : ℕ} {q : Fin (K+1) → ℝ} (hs : ∑ i, q i = 1) :
    (∑ j : Fin T → Fin (K+1), ∏ t, q (j t)) = 1 := by
  simpa [hs] using (Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset (Fin (K+1)))) (fun _ i => q i)).symm

private theorem bounded_series {K : ℕ} (q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (d : ℝ) (hd : 0 < d) (hd' : d<1) (f : ℕ → (ℕ → Fin (K+1)) → ℝ) {M : ℝ} (hb : ∀ T ι, |f T ι| ≤ M) :
    Summable (fun k : ℕ => d*(1-d)^k * ∑ j : Fin (k+1) → Fin (K+1), (∏ t, q (j t)) * f (k+1) (extendPath j)) := by
  refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (sub_nonneg.mpr hd'.le) (sub_lt_self 1 hd)).mul_left d).mul_right M) ?_
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr hd'.le) _))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j : Fin (k+1) → Fin (K+1), (∏ t, q (j t))*M := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (hq _).le)]
      exact mul_le_mul_of_nonneg_left (hb _ _) (Finset.prod_nonneg fun _ _ => (hq _).le)
    _ = _ := by rw [← Finset.sum_mul, weights hs,one_mul]

private theorem sw_diff {K : ℕ} (q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
    (d e : ℝ) (hd : 0 < d) (hd' : d < 1) (f g : ℕ → (ℕ → Fin (K+1)) → ℝ) {M N : ℝ}
    (hf : ∀ T j, |f T j| ≤ M) (hg : ∀ T j, |g T j| ≤ N) :
    (swExp q d f - swExp q d g)/e = swExp q d (fun T j => (f T j-g T j)/e) := by
  have s0 := bounded_series q hq hs d hd hd' f hf
  have s1 := bounded_series q hq hs d hd hd' g hg
  unfold swExp
  rw [← s0.tsum_sub s1, ← tsum_div_const]
  apply tsum_congr
  intro k
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib]

private theorem shifted_slope (D : ℝ → ℝ) (p a : ℝ) (hd : DifferentiableAt ℝ D p) :
    Tendsto (fun e => (D (p + a * e) - D (p - e)) / e) (𝓝[>] 0) (𝓝 ((a + 1) * deriv D p)) := by
  have h₁ : HasDerivAt (fun e : ℝ => p + a * e) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).const_add p)
  have h₂ : HasDerivAt (fun e : ℝ => p - e) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub p)
  have ha := (hd.hasDerivAt.comp_of_eq 0 h₁ (by simp)).sub
    (hd.hasDerivAt.comp_of_eq 0 h₂ (by simp))
  have h := ha.tendsto_slope_zero.mono_left (nhdsWithin_mono _ (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))
  simpa [Function.comp_def, div_eq_inv_mul, smul_eq_mul,add_mul,mul_add,mul_comm] using h

theorem solution (V pstar q γ : ℝ) (hp : 0 < pstar) (hq : 0 < q ∧ q < 1) (P : Population)
    (hP : IsModel V P) (hγ : ∀ ω, P.pat ω = γ) (hA1 : ∃ Γ, Assumption1 Γ P)
    (hA2 : Assumption2 P) (hA3 : ∃ ϵ0 d0 ρ : ℝ, 0 < ϵ0 ∧ Assumption3 pstar ϵ0 d0 ρ P)
    (hmeas : ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ twoS pstar ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (twoS pstar ϵ) (twoQ q) δ P) :
    ∃ lim1 : ℝ → ℝ,
      (∀ᶠ ϵ in 𝓝[>] (0 : ℝ),
        (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable (twoQ q) δ (naiveSameDay pstar q P ϵ δ)) ∧
        Tendsto (fun δ => swExp (twoQ q) δ (naiveSameDay pstar q P ϵ δ)) (𝓝[>] 0) (𝓝 (lim1 ϵ))) ∧
      Tendsto lim1 (𝓝[>] 0) (𝓝 ((1 + γ / (1 - γ) * q) * demandGradient P pstar)) := by
  let a := γ / (1 - γ) * q
  let L := fun e => (avgDemand P (pstar + a * e) - avgDemand P (pstar - e)) / e
  refine ⟨L, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with e he hep
    change 0 < e at he
    change e < pstar at hep
    let Q := twoQ q
    let S := twoS pstar e
    have hQ (i) : 0 < Q i := by fin_cases i <;> simp [Q,twoQ] <;> linarith [hq.1,hq.2]
    have hs : ∑ i, Q i = 1 := by simp [Q,twoQ,Fin.sum_univ_two]
    have hS (i) : 0 ≤ S i ∧ S i ≤ pstar := by fin_cases i <;> constructor <;> change _ ≤ _ <;> simp [S,twoS] <;> linarith
    have anti : StrictAnti S := by
      intro x y h; fin_cases x <;> fin_cases y <;> simp_all [S,twoS,Fin.lt_def]
    obtain ⟨Γ,hΓ⟩ := hA1
    let N (i : Fin 2) (d : ℝ) (T : ℕ) (j : ℕ → Fin 2) := Nagg S Q d P T j i
    have hN (i d T j) : |N i d T j| ≤ 1 / Q i := Nbound S Q d V P hP i (hQ i) T j
    have near : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 :=
      (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
    constructor
    · filter_upwards [near] with d hd
      apply bounded_series Q hQ hs d hd.1 hd.2 (fun T j => |(N 0 d T j - N 1 d T j)/e|) (M := (1/Q 0+1/Q 1)/e)
      intro T j
      change abs (abs ((N 0 d T j - N 1 d T j) / e)) ≤ (1/Q 0+1/Q 1)/e
      simp only [abs_abs, abs_div, abs_of_pos he]
      exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add (hN 0 d T j) (hN 1 d T j))) he.le
    · have hm (i : Fin 2) := same_day_fixed_price_mean S Q V pstar Γ γ P hP hΓ hγ hA2 hS anti hQ hs i
      have hz0 : S 0 + optionValue S Q γ (S 0) = pstar + a*e := by
        simp [S,Q,twoS,twoQ,optionValue,Fin.sum_univ_two, he.le,a]; ring
      have hz1 : S 1 + optionValue S Q γ (S 1) = pstar-e := by
        simp [S,Q,twoS,twoQ,optionValue,Fin.sum_univ_two, he.le]
      have hm0 := hm 0
      have hm1 := hm 1
      rw [hz0] at hm0; rw [hz1] at hm1
      apply ((hm0.sub hm1).div_const e).congr'
      filter_upwards [near] with d hd
      exact sw_diff Q hQ hs d e hd.1 hd.2 (N 0 d) (N 1 d) (hN 0 d) (hN 1 d)
  · simpa [a,demandGradient, add_comm] using shifted_slope (avgDemand P) pstar a (hA2.2.1 pstar)
