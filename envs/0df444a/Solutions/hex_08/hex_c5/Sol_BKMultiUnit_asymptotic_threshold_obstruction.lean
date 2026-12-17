-- Prove2me | solution 1 for BKMultiUnit.asymptotic_threshold_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:21:29.754881+00:00
-- url     : https://prove2.me/submissions/4b6eb1cc-2487-4e9b-97da-c67a5a34d5e7

import Theorems.hex_7a.hex_f1.Thm_BayesProphet_MultiSec_binomial_chernoff_hoeffding
import Theorems.hex_9c.hex_f5.Thm_BKMultiUnit_endpoint_revenue_bounds
import Theorems.hex_65.hex_a3.Thm_BKMultiUnit_extremal_fixed_supply_test
import Theorems.hex_64.hex_9b.Thm_BKMultiUnit_truncExp_model
import Theorems.hex_c3.hex_01.Thm_BKMultiUnit_truncGP_model

open MeasureTheory Set Filter MatrixCompletion BKMultiUnit Finset
open scoped ENNReal Topology

private lemma mass_nonneg (n j : ℕ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : 0 ≤ binomialCardinalityProb n j p := by
  have := hp.1; have := sub_nonneg.mpr hp.2; unfold binomialCardinalityProb; positivity

private lemma mass_sum (n : ℕ) (p : ℝ) : ∑ j ∈ range (n+1), binomialCardinalityProb n j p = 1 := by
  have H := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at H
  rw [H]
  exact sum_congr rfl fun j _ => by unfold binomialCardinalityProb; ring

private lemma mass_mean (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n+1), (j:ℝ)*binomialCardinalityProb n j p = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have H (j : ℕ) : ((j+1:ℕ):ℝ)*binomialCardinalityProb (n+1) (j+1) p =
        (((n+1:ℕ):ℝ)*p)*binomialCardinalityProb n j p := by
      have h : ((n+1:ℕ):ℝ)*(n.choose j:ℝ) = ((n+1).choose (j+1):ℝ)*((j+1:ℕ):ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq n j
      simp only [binomialCardinalityProb,Nat.add_sub_add_right,pow_succ]
      linear_combination (norm := ring_nf) -(p^j*p*(1-p)^(n-j))*h
    simp_rw [H,← mul_sum,mass_sum,mul_one]

private lemma sum_cdf (N s : ℕ) (hs : s ≤ N) (p : ℝ) :
    binomialLowerTailProb N s p = ∑ j ∈ (range (N+1)).filter (fun j => j ≤ s), binomialCardinalityProb N j p := by
  unfold binomialLowerTailProb
  congr 1; ext j; simp; omega

private lemma low_chernoff {N s : ℕ} {p δ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hs : (s:ℝ) ≤ (p-δ)*N) (hsN : s ≤ N) :
    binomialLowerTailProb N s p ≤ Real.exp (-2*δ^2*N) := by
  rw [sum_cdf _ _ hsN]
  refine le_trans ?_ (BayesProphet.MultiSec.binomial_chernoff_hoeffding N p δ hp.1 hp.2 hδ.le).1
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; obtain ⟨hj,hjs⟩ := mem_filter.mp hj
    apply mem_filter.mpr; refine ⟨hj,?_⟩
    have h : (j:ℝ) ≤ s := by exact_mod_cast hjs
    linarith
  · intro i _ _; exact mass_nonneg N i hp

private lemma high_chernoff {N s : ℕ} {p δ : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hs : (p+δ)*N ≤ (s:ℝ)) (hsN : s ≤ N) :
    1-binomialLowerTailProb N s p ≤ Real.exp (-2*δ^2*N) := by
  rw [← mass_sum N p,sum_cdf _ _ hsN]
  have he := sum_filter_add_sum_filter_not (range (N+1)) (fun j => j ≤ s) (fun j => binomialCardinalityProb N j p)
  rw [← he,add_sub_cancel_left]
  refine le_trans ?_ (BayesProphet.MultiSec.binomial_chernoff_hoeffding N p δ hp.1 hp.2 hδ.le).2
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj; obtain ⟨hj,hjs⟩ := mem_filter.mp hj
    apply mem_filter.mpr; refine ⟨hj,?_⟩
    have h : (s:ℝ) < j := by exact_mod_cast (lt_of_not_ge hjs)
    linarith
  · intro i _ _; exact mass_nonneg N i hp

private lemma small_exp {δ : ℝ} (hδ : 0 < δ) (k : ℕ → ℕ) :
    Tendsto (fun n : ℕ => Real.exp (-2*δ^2*(n+k n:ℕ))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hδ] : -2*δ^2 < 0)
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_add_right n (k n)) tendsto_id)


private lemma allocated_lower (n m : ℕ) {θ p : ℝ} (hθ : 0 ≤ θ) (hθm : θ*n ≤ m) (hm : m ≤ n) (hp : p ∈ Icc (0:ℝ) 1) :
    θ*n*(1-binomialLowerTailProb n ⌊θ*n⌋₊ p) ≤
    ∑ j ∈ range (n+1), (min m j:ℕ)*binomialCardinalityProb n j p := by
  let j := ⌊θ*n⌋₊
  have hj : j ≤ n := Nat.floor_le_of_le ((hθm.trans (by exact_mod_cast hm)) : θ*n ≤ (n:ℝ))
  rw [sum_cdf _ _ hj,← mass_sum n p]
  have he := sum_filter_add_sum_filter_not (range (n+1)) (fun i => i ≤ j) (fun i => binomialCardinalityProb n i p)
  rw [← he,add_sub_cancel_left,mul_sum]
  rw [sum_filter]
  apply sum_le_sum; intro i _
  by_cases hi : i ≤ j
  · simp only [hi,not_true_eq_false,if_false]; exact mul_nonneg (Nat.cast_nonneg _) (mass_nonneg n i hp)
  · simp only [hi,not_false_eq_true,if_true]
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg n i hp)
    have hi' : θ*n < (i:ℝ) := (Nat.floor_lt (by positivity)).mp (lt_of_not_ge hi)
    rcases le_total m i with h|h
    · simpa [Nat.min_eq_left h] using hθm
    · simpa [Nat.min_eq_right h] using hi'.le

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] {a Γ α σ x η y : ℝ}
    (ha : 0 < a) (hcap : ∀ᵐ v ∂μ, v ≤ a) (hp : μ.real (Ici a) = 1/a)
    (hr : IsMonopolyReserve μ a) (hα : 1/a ≤ α) (hσ : 0 < σ)
    (hx : 0 ≤ x) (hη : 0 < η) (hy : 0 < y) (hyΓ : y < Γ)
    (ht : ∀ u ∈ Icc σ 1, μ.real (Ici (y/u)) ≤ u/(1+x+η)) :
    ∀ᶠ n : ℕ in atTop, ∀ m s k : ℕ, α*n ≤ m → m ≤ n → σ*n ≤ s → s ≤ n → (k:ℝ) ≤ x*n →
      ¬ ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ := by
  have hΓ : 0 < Γ := hy.trans hyΓ
  let p := 1/a
  have hpp : p ∈ Icc (0:ℝ) 1 := ⟨(one_div_pos.mpr ha).le,by
    rw [show p=μ.real (Ici a) from hp.symm]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici a)))⟩
  have hrev : Γ*a*p = Γ := by dsimp [p]; field_simp
  have hgap : y/(Γ*a) < p := (div_lt_iff₀ (mul_pos hΓ ha)).mpr (by linarith only [hyΓ,hrev,le_of_eq (by ring : Γ*a*p = p*(Γ*a))])
  obtain ⟨θ,hθy,hθp⟩ := exists_between hgap
  have hθ : 0 < θ := (div_pos hy (mul_pos hΓ ha)).trans hθy
  let δ := p-θ
  have hδ : 0 < δ := sub_pos.mpr hθp
  let d := σ*(1/(1+x)-1/(1+x+η))
  have hrec : 0 < 1/(1+x)-1/(1+x+η) := sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) (by linarith))
  have hd : 0 < d := mul_pos hσ hrec
  let e (d : ℝ) (n : ℕ) := Real.exp (-2*d^2*n)
  have elim (b : ℝ) (hb : 0 < b) : Tendsto (e b) atTop (𝓝 0) := by simpa [e] using small_exp hb (fun _ => 0)
  have lhs : Tendsto (fun n => Γ*a*θ*(1-e δ n)) atTop (𝓝 (Γ*a*θ)) := by
    simpa using (tendsto_const_nhds.sub (elim δ hδ) : Tendsto (fun n => 1-e δ n) atTop (𝓝 (1-0))).const_mul (Γ*a*θ)
  have rhs : Tendsto (fun n => y+a*e d n) atTop (𝓝 y) := by
    simpa using ((elim d hd).const_mul a).const_add y
  have hyθ : y < Γ*a*θ := by simpa [mul_comm θ] using (div_lt_iff₀ (mul_pos hΓ ha)).mp hθy
  filter_upwards [rhs.eventually_lt lhs hyθ,eventually_gt_atTop (0:ℕ)] with n hstrict hn
  intro m s k hm hmn hs hsn hk H
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  let u := (s:ℝ)/n
  have hu : u ∈ Icc σ 1 := ⟨(le_div_iff₀ hn0).mpr hs,(div_le_one hn0).mpr (by exact_mod_cast hsn)⟩
  have hu0 := hσ.trans_le hu.1
  let z := y/u
  have hz := div_pos hy hu0
  let w := μ.real (Ici z)
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨ENNReal.toReal_nonneg,ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := μ) (s := Ici z)))⟩
  have hid : u*n = s := div_mul_cancel₀ _ hn0.ne'
  have hNpos : 0 < ((n+k:ℕ):ℝ) := by positivity
  have hrnk : w+d ≤ (s:ℝ)/(n+k:ℕ) := calc
    _ ≤ u/(1+x+η)+u*(1/(1+x)-1/(1+x+η)) := add_le_add (ht u hu) (mul_le_mul_of_nonneg_right hu.1 hrec.le)
    _ = u/(1+x) := by ring
    _ ≤ (s:ℝ)/(n+k:ℕ) := by
      rw [div_le_div_iff₀ (by linarith) hNpos]
      push_cast; nlinarith only [hid,mul_le_mul_of_nonneg_left hk hu0.le,congrArg (·*x) hid]
  have hcon := high_chernoff hw hd ((le_div_iff₀ hNpos).mp hrnk) (hsn.trans (Nat.le_add_right ..))
  have heN : Real.exp (-2*d^2*(n+k:ℕ)) ≤ e d n := by
    apply Real.exp_le_exp.mpr; push_cast
    nlinarith only [mul_nonneg (sq_nonneg d) (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hθm : θ*n ≤ m := (mul_le_mul_of_nonneg_right (hθp.le.trans hα) hn0.le).trans hm
  have hfl : ((⌊θ*n⌋₊:ℕ):ℝ) ≤ θ*n := Nat.floor_le (by positivity)
  have hjn := Nat.floor_le_of_le (hθm.trans (by exact_mod_cast hmn : (m:ℝ) ≤ n))
  have hc := low_chernoff hpp hδ (s := ⌊θ*n⌋₊) (by dsimp [δ]; linarith only [hfl]) hjn
  have hAB := allocated_lower n m hθ.le hθm hmn hpp
  let A := ∑ j ∈ range (n+1), (min m j:ℕ)*binomialCardinalityProb n j p
  have hA : θ*n*(1-e δ n) ≤ A := le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) (mul_nonneg hθ.le hn0.le)) hAB
  obtain ⟨ho,hv⟩ := endpoint_revenue_bounds μ a ha.le hcap m n s (n+k)
  have htgt := (mul_le_mul_of_nonneg_left (le_iSup₂_of_le a hr le_rfl : revOPTWith m n μ a ≤ revOPT m n μ) zero_le).trans (H.trans ((hv z hz).2))
  rw [ho,hp,← ENNReal.ofReal_mul hΓ.le] at htgt
  have hh := (ENNReal.ofReal_le_ofReal_iff' (q := (s:ℝ)*(z+a*(1-binomialLowerTailProb (n+k) s w)))).mp htgt
  have hprob : 0 ≤ 1-binomialLowerTailProb (n+k) s w := by
    rw [sub_nonneg,← mass_sum (n+k) w]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => mass_nonneg _ _ hw
  have hh' : Γ*(a*A) ≤ (s:ℝ)*(z+a*(1-binomialLowerTailProb (n+k) s w)) :=
    hh.elim id fun h => h.trans (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hz.le (mul_nonneg ha.le hprob)))
  have hsZ : (s:ℝ)*z = n*y := by
    dsimp only [z]; field_simp [hu0.ne']; nlinarith only [hid,congrArg (·*y) hid]
  have Hup : (s:ℝ)*(z+a*(1-binomialLowerTailProb (n+k) s w)) ≤ n*(y+a*e d n) := by
    have ht' := hcon.trans heN
    rw [mul_add,hsZ,mul_add]; apply add_le_add (le_refl _)
    exact mul_le_mul (by exact_mod_cast hsn) (mul_le_mul_of_nonneg_left ht' ha.le) (mul_nonneg ha.le hprob) hn0.le
  change y+a*e d n < Γ*a*θ*(1-e δ n) at hstrict
  nlinarith only [hh'.trans Hup,mul_le_mul_of_nonneg_left hA (mul_nonneg hΓ.le ha.le),mul_lt_mul_of_pos_left hstrict hn0]
