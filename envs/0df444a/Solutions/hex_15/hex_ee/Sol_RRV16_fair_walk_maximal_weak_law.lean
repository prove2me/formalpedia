-- Prove2me | solution 1 for RRV16.fair_walk_maximal_weak_law
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:57:37.392478+00:00
-- url     : https://prove2.me/submissions/522cf53a-237c-43b4-b748-394a58e6f453

import Theorems.hex_2d.hex_9c.Thm_EthierKurtz_berry_esseen_bounded_independent
import Theorems.hex_c9.hex_27.Thm_BanditAlgorithm_standardGaussian_mills_lower_bound

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

-- A first-crossing bound on the finite binary tree.
private noncomputable def rrv_weak_max_hit :
    (n : ℕ) → (Fin n → Bool) → ℝ → ℝ → ℝ
  | 0, _, _, u => if u ≤ 0 then 1 else 0
  | n + 1, w, b, u => if u ≤ 0 then 1 else if 1 ≤ b then
      rrv_weak_max_hit n (fun i => w i.succ) (b-1) (u - if w 0 then 1 else -1) else 0

private theorem rrv_weak_max_hit_nonneg (n : ℕ) (w : Fin n → Bool) (b u : ℝ) :
    0 ≤ rrv_weak_max_hit n w b u := by
  induction n generalizing b u with
  | zero => simp only [rrv_weak_max_hit]; split <;> norm_num
  | succ n ih =>
    simp only [rrv_weak_max_hit]
    split
    · norm_num
    split
    · apply ih
    · norm_num

private theorem rrv_weak_max_witness (n : ℕ) (w : Fin n → Bool) (b u : ℝ)
    (j : Fin n) (hj : (j.val : ℝ) + 1 ≤ b)
    (hs : u ≤ ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) :
    rrv_weak_max_hit n w b u = 1 := by
  induction n generalizing b u with
  | zero => exact j.elim0
  | succ n ih =>
    simp only [rrv_weak_max_hit]
    by_cases hu : u ≤ 0
    · simp [hu]
    have hb : 1 ≤ b := by have := Nat.cast_nonneg (α := ℝ) j.val; linarith
    rw [if_neg hu, if_pos hb]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ] at hs
      simp at hs
      have h : u - (if w 0 then (1:ℝ) else -1) ≤ 0 := by linarith
      cases n <;> simp [rrv_weak_max_hit,h]
    | succ j =>
      apply ih (fun i => w i.succ) (b-1) _ j
      · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hj
        linarith
      · rw [Fin.sum_univ_succ] at hs
        simp only [Fin.zero_le, if_true, Fin.succ_le_succ_iff] at hs
        linarith

private theorem rrv_weak_max_weight (n : ℕ) (b u t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (∑ w : Fin n → Bool, rrv_weak_max_hit n w b u) ≤
      (2 : ℝ)^n * Real.exp (-t*u + b*t^2/2) := by
  induction n generalizing b u with
  | zero =>
    have h : (0:ℝ) ≤ b * t^2 / 2 := by positivity
    by_cases hu : u ≤ 0
    · have h' : 0 ≤ -t*u + b*t^2/2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hu]
      simpa [rrv_weak_max_hit,hu] using Real.one_le_exp h'
    · simp [rrv_weak_max_hit,hu, (Real.exp_pos _).le]
  | succ n ih =>
    by_cases hu : u ≤ 0
    · have hexp : 1 ≤ Real.exp (-t*u + b*t^2/2) :=
        Real.one_le_exp (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hu, mul_nonneg hb (sq_nonneg t)])
      simpa [rrv_weak_max_hit,hu] using mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ (2:ℝ)^(n+1) by positivity)
    by_cases hb1 : 1 ≤ b
    · let H (w : Fin (n+1) → Bool) := rrv_weak_max_hit (n+1) w b u
      have hsplit : (∑ w : Fin (n+1) → Bool, H w) =
          (∑ w : Fin n → Bool, rrv_weak_max_hit n w (b-1) (u-1)) +
          ∑ w : Fin n → Bool, rrv_weak_max_hit n w (b-1) (u+1) := by
        let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
        rw [← e.sum_comp H, Fintype.sum_prod_type, Fintype.sum_bool]
        simp [H,e,Fin.consEquiv,rrv_weak_max_hit,hu,hb1]
      change (∑ w : Fin (n+1) → Bool, H w) ≤ _
      rw [hsplit]
      have hp := ih (b-1) (u-1) (by linarith)
      have hm := ih (b-1) (u+1) (by linarith)
      refine (add_le_add hp hm).trans ?_
      let A := -t*u+(b-1)*t^2/2
      have h₁ : -t*(u-1)+(b-1)*t^2/2 = A + t := by dsimp [A];ring
      have h₂ : -t*(u+1)+(b-1)*t^2/2 = A + -t := by dsimp [A];ring
      have h₃ : -t*u+b*t^2/2 = A + t^2/2 := by dsimp [A];ring
      rw [h₁,h₂,h₃, Real.exp_add A t, Real.exp_add A (-t), Real.exp_add A (t^2/2), pow_succ (2:ℝ) n]
      have hcosh := Real.cosh_le_exp_half_sq t
      rw [Real.cosh_eq] at hcosh
      have h := mul_le_mul_of_nonneg_left hcosh
        (show 0 ≤ 2 * (2:ℝ)^n * Real.exp A by positivity)
      linarith only [h]
    · simp [rrv_weak_max_hit,hu,hb1, (Real.exp_pos _).le]

private theorem rrv_weak_maximal_hoeffding (n : ℕ) (b u : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    ((Finset.univ.filter (fun w : Fin n → Bool => ∃ j : Fin n,
      (j.val : ℝ) + 1 ≤ b ∧ u ≤ ∑ i : Fin n,
        if i ≤ j then (if w i then (1 : ℝ) else -1) else 0)).card : ℝ) / (2:ℝ)^n ≤
      Real.exp (-(u^2)/(2*b)) := by
  classical
  let E (w : Fin n → Bool) := ∃ j : Fin n, (j.val : ℝ) + 1 ≤ b ∧
    u ≤ ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0
  change ((Finset.univ.filter E).card : ℝ) / 2^n ≤ _
  rw [div_le_iff₀ (show (0:ℝ) < 2^n by positivity), ← Finset.sum_boole E]
  calc
    _ ≤ ∑ w : Fin n → Bool, rrv_weak_max_hit n w b u := by
      apply Finset.sum_le_sum
      intro w _
      by_cases h : E w
      · rcases h with ⟨j,hj,hs⟩
        rw [if_pos (show E w from ⟨j,hj,hs⟩),rrv_weak_max_witness n w b u j hj hs]
      · rw [if_neg h]
        apply rrv_weak_max_hit_nonneg
    _ ≤ _ := by
      have h := rrv_weak_max_weight n b u (u/b) hb.le (div_nonneg hu hb.le)
      have he : -(u / b) * u + b * (u / b) ^ 2 / 2 = -(u^2)/(2*b) := by
        field_simp
        ring
      rw [he] at h
      rwa [mul_comm (Real.exp _) ]

-- Peel prefix lengths into geometric intervals to obtain the sharp upper tail.
private theorem rrvWeakUpper (a : ℝ) (ha : Real.sqrt 2 < a) :
    Tendsto (fun n : ℕ =>
      let M (w : Fin n → Bool) := ⨆ j : Fin n,
        (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) /
          Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
      ((Finset.univ.filter (fun w : Fin n → Bool => a ≤ M w)).card : ℝ) /
        (2 : ℝ) ^ n) atTop (𝓝 0) := by
  classical
  have ha' : 0 < a := lt_of_le_of_lt (Real.sqrt_nonneg _) ha
  have hasq : 2 < a ^ 2 := by
    nlinarith [sq_lt_sq' (show -a < Real.sqrt 2 by linarith [Real.sqrt_nonneg 2]) ha,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  let q := (1 + a ^ 2 / 2) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let β := a ^ 2 / (2 * q)
  have hβ : 1 < β := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * q)).2
    dsimp [q]
    linarith
  let L (n : ℕ) := Real.log (Real.log (n : ℝ))
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have decay (c : ℝ) (hc : c < 0) : Tendsto (fun n => Real.exp (c * L n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg hc)
  have decay₁ := decay (-β) (by linarith)
  have decay₂ := (decay (1-β) (by linarith)).div_const (Real.log q)
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ (by simpa using decay₁.add decay₂)
  filter_upwards [eventually_ge_atTop 2, hL.eventually_gt_atTop 0] with n hn hLpos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let S (w : Fin n → Bool) (j : Fin n) : ℝ :=
    ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0
  let time (j : Fin n) : ℝ := (j.val : ℝ) + 1
  let M (w : Fin n → Bool) := ⨆ j : Fin n, S w j / Real.sqrt (time j * L n)
  let F := Finset.univ.filter (fun w : Fin n → Bool => a ≤ M w)
  let K := ⌊Real.logb q n⌋₊ + 1
  let block (k : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => ∃ j : Fin n,
    time j ≤ q^(k+1) ∧ a * Real.sqrt (q^k * L n) ≤ S w j)
  have cover : F ⊆ (Finset.range K).biUnion block := by
    intro w hw
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : Fin n => S w j / Real.sqrt (time j * L n))
    have hval : a ≤ S w j / Real.sqrt (time j * L n) := by
      rw [hj]; exact (Finset.mem_filter.mp hw).2
    have ht : 1 ≤ time j := by simp [time]
    have ht0 : 0 < time j := by linarith
    have htn : time j ≤ n := by
      dsimp [time]
      exact_mod_cast (show j.val + 1 ≤ n by omega)
    let k := ⌊Real.logb q (time j)⌋₊
    have hmem : k ∈ Finset.range K := Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      Nat.floor_mono (Real.logb_le_logb_of_le hq ht0 htn)
    have hk : q ^ k ≤ time j := by
      rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hq ht0]
      exact Nat.floor_le (Real.logb_nonneg hq ht)
    have hk' : time j < q ^ (k + 1) := by
      rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow hq ht0]
      push_cast
      exact Nat.lt_floor_add_one _
    refine Finset.mem_biUnion.mpr ⟨k, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hk'.le, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hLpos.le)) ha'.le).trans
      ((le_div_iff₀ (Real.sqrt_pos.2 (mul_pos ht0 hLpos))).1 hval)
  have slab (k : ℕ) : ((block k).card : ℝ) / (2 : ℝ)^n ≤ Real.exp (-β * L n) := by
    have hpk : 0 < q^k := pow_pos hq0 _
    have h := rrv_weak_maximal_hoeffding n (q^(k+1)) (a * Real.sqrt (q^k * L n))
      (pow_pos hq0 _) (mul_nonneg ha'.le (Real.sqrt_nonneg _))
    change ((block k).card : ℝ) / (2:ℝ)^n ≤ _ at h
    refine h.trans (le_of_eq (congrArg Real.exp ?_))
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hpk.le hLpos.le), pow_succ]
    dsimp [β]
    field_simp
    rw [pow_succ]
  have hcard : F.card ≤ ∑ k ∈ Finset.range K, (block k).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hcard' : (F.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((block k).card : ℝ) := by exact_mod_cast hcard
  have hK : (K : ℝ) ≤ Real.log (n : ℝ) / Real.log q + 1 := by
    dsimp [K]; push_cast
    have h := Nat.floor_le (Real.logb_nonneg hq hn')
    exact add_le_add h (le_refl 1)
  have hexp : Real.exp (L n) = Real.log (n : ℝ) := by
    apply Real.exp_log
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  change (F.card : ℝ) / (2:ℝ)^n ≤ _
  calc
    _ ≤ (∑ k ∈ Finset.range K, ((block k).card : ℝ)) / (2:ℝ)^n :=
      div_le_div_of_nonneg_right hcard' (by positivity)
    _ = ∑ k ∈ Finset.range K, ((block k).card : ℝ) / (2:ℝ)^n := Finset.sum_div ..
    _ ≤ ∑ _k ∈ Finset.range K, Real.exp (-β * L n) := Finset.sum_le_sum (fun k _ => slab k)
    _ = (K : ℝ) * Real.exp (-β * L n) := by simp
    _ ≤ (Real.log n / Real.log q + 1) * Real.exp (-β * L n) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = _ := by
      rw [← neg_mul]
      rw [← hexp, show (1 - β) * L n = L n + -β * L n by ring, Real.exp_add]
      ring

-- Apply the finite independent-summand Berry–Esseen bound on the uniform binary cube.
private theorem rrvWeakBinomialBE (m : ℕ) (hm : 0 < m) (z : ℝ) :
    1 - cdf (gaussianReal 0 1) z - 7 / Real.sqrt (m : ℝ) ≤
      ((Finset.univ.filter (fun w : Fin m → Bool => z * Real.sqrt (m:ℝ) ≤
        ∑ i : Fin m, if w i then (1:ℝ) else -1)).card : ℝ) / (2:ℝ)^m := by
  classical
  let μ := (PMF.uniformOfFintype Bool).toMeasure
  let P := Measure.pi (fun _ : Fin m => μ)
  let s := Real.sqrt (m : ℝ)
  let ξ (i : Fin m) (w : Fin m → Bool) := (if w i then (1:ℝ) else -1) / s
  let g (b : Bool) := (if b then (1:ℝ) else -1) / s
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hs_sq : s^2 = (m:ℝ) := Real.sq_sqrt (by positivity)
  have hind : iIndepFun ξ P := iIndepFun_pi (μ := fun _ : Fin m => μ) (X := fun _ => g)
    (fun _ => (measurable_of_countable g).aemeasurable)
  have hmean (i : Fin m) : ∫ w, ξ i w ∂P = 0 := by
    change (∫ w, g (w i) ∂Measure.pi (fun _ : Fin m => μ)) = 0
    rw [integral_comp_eval (measurable_of_countable g).aestronglyMeasurable]
    dsimp [μ]
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp [PMF.uniformOfFintype_apply,g]
    ring
  have hsone : 1 ≤ s := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by exact_mod_cast hm)
    simpa [s] using h
  have habs (i : Fin m) (w : Fin m → Bool) : |ξ i w| ≤ 1/s := by
    cases h : w i <;> simp [ξ,h,abs_div,abs_of_pos hs]
  have hvar : ∑ i : Fin m, ∫ w, ξ i w ^ 2 ∂P = 1 := by
    have hsq (w : Fin m → Bool) (i : Fin m) : ξ i w ^ 2 = 1 / (m:ℝ) := by
      cases h : w i <;> simp [ξ,h,div_pow,hs_sq]
    simp_rw [hsq]
    simp [Nat.ne_of_gt hm]
  have hbe := EthierKurtz.berry_esseen_bounded_independent (P := P) ξ hind
    (fun _ => measurable_of_countable _) (one_div_pos.mpr hs) habs hmean hvar
    (div_le_one_of_le₀ hsone hs.le) z
  let E := Finset.univ.filter (fun w : Fin m → Bool => z * s ≤
    ∑ i : Fin m, if w i then (1:ℝ) else -1)
  have hset : {w : Fin m → Bool | (∑ i, ξ i w) < z} = (E : Set (Fin m → Bool))ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, E, Finset.mem_filter,
      Finset.mem_univ,true_and, not_le]
    simp only [ξ, ← Finset.sum_div]
    exact div_lt_iff₀ hs
  have hatom (w : Fin m → Bool) : P.real {w} = (2:ℝ)⁻¹ ^ m := by
    simp [measureReal_def,P,Measure.pi_singleton,μ,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
  have hE : P.real (E : Set (Fin m → Bool)) = (E.card : ℝ) / (2:ℝ)^m := by
    rw [← sum_measureReal_singleton E]
    simp only [hatom,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,inv_pow]
  change 1 - cdf (gaussianReal 0 1) z - 7/s ≤ (E.card : ℝ) / (2:ℝ)^m
  change |P.real _ - cdf (gaussianReal 0 1) z| ≤ 7 * (1/s) at hbe
  rw [hset,measureReal_compl E.measurableSet,probReal_univ,hE] at hbe
  rw [div_eq_mul_inv (7:ℝ)]
  rw [one_div] at hbe
  linarith [(abs_le.mp hbe).2]

-- For sufficiently long blocks, the strict crossing probability dominates a negative power of log n.
private theorem rrvWeakBinLower (c : ℝ) (hc : 0 < c) (hc₂ : c < Real.sqrt 2) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n : ℝ) ^ (1/4 : ℝ) ≤ (m : ℝ) →
      (Real.log (n : ℝ)) ^ (-α) ≤ ((Finset.univ.filter (fun w : Fin m → Bool =>
        c * Real.sqrt ((m : ℝ) * Real.log (Real.log (n : ℝ))) <
          ∑ i : Fin m, if w i then (1 : ℝ) else -1)).card : ℝ) / (2 : ℝ)^m := by
  classical
  obtain ⟨d, hcd, hd₂⟩ := exists_between hc₂
  have hd : 0 < d := hc.trans hcd
  let β := d^2 / 2
  have hβ : β < 1 := by
    have hs := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2] : -Real.sqrt 2 < d) hd₂
    dsimp [β]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨α, hβα, hα⟩ := exists_between hβ
  have hα₀ : 0 < α := lt_trans (by dsimp [β]; positivity) hβα
  refine ⟨α, hα₀, hα, ?_⟩
  obtain ⟨D, hD, hMills⟩ := BanditAlgorithm.standardGaussian_mills_lower_bound
  let L (n : ℕ) := Real.log (Real.log (n : ℝ))
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hratio := ((tendsto_exp_mul_div_rpow_atTop 1 (α-β) (by linarith)).comp hL
    ).eventually_ge_atTop (2*(d+1)/D)
  have herr := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually ((isLittleO_log_rpow_rpow_atTop α (by norm_num : (0:ℝ) < 1/8)).bound
    (by norm_num : (0:ℝ) < 1/7))
  filter_upwards [hratio, herr, hL.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hr he hlarge hn
  intro m hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn' _) hm
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm'
  have hLp : 0 < L n := by linarith
  let z := d * Real.sqrt (L n)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzp : 0 < z+1 := by linarith
  have hroot : Real.sqrt (L n) ≤ L n := by
    nlinarith [Real.sq_sqrt hLp.le, Real.sqrt_nonneg (L n), sq_nonneg (L n - 1),
      mul_self_le_mul_self (by positivity : 0 ≤ (1 : ℝ)) hlarge]
  have hsz : z+1 ≤ (d+1)*L n := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left hroot hd.le]
  change 2*(d+1)/D ≤ Real.exp ((α-β)*L n) / (L n)^((1:ℝ)) at hr
  rw [Real.rpow_one] at hr
  have hrat : 2*(z+1) ≤ D*Real.exp ((α-β)*L n) := by
    have h := (div_le_div_iff₀ hD hLp).mp hr
    nlinarith
  let p := (Real.log (n:ℝ)) ^ (-α)
  have hp : p = Real.exp (-α * L n) := by
    dsimp [p,L]; rw [Real.rpow_def_of_pos hlog, mul_comm]
  have hsmall : 2*p ≤ 1 - cdf (gaussianReal 0 1) z := by
    have hh := mul_le_mul_of_nonneg_right hrat (Real.exp_pos (-α * L n)).le
    have hprod : Real.exp ((α-β)*L n) * Real.exp (-α*L n) = Real.exp (-β*L n) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc D, hprod] at hh
    have hsq : -z^2/2 = -β*L n := by
      dsimp [z,β]; rw [mul_pow, Real.sq_sqrt hLp.le]; ring
    have htail := hMills z hz
    rw [hsq] at htail
    have hmeas : (gaussianReal 0 1).real (Set.Ioi z) = 1 - cdf (gaussianReal 0 1) z := by
      rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    rw [hmeas] at htail
    apply le_trans _ htail
    rw [div_mul_eq_mul_div, le_div_iff₀ hzp, hp]
    linarith
  have hberry : 7 / Real.sqrt (m:ℝ) ≤ p := by
    have hpow : 0 < (Real.log (n:ℝ))^α := Real.rpow_pos_of_pos hlog _
    have hns : (n:ℝ)^(1/8:ℝ) ≤ Real.sqrt (m:ℝ) := by
      calc
        _ = Real.sqrt ((n:ℝ)^(1/4:ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le]; norm_num
        _ ≤ _ := Real.sqrt_le_sqrt hm
    change ‖Real.log (n:ℝ) ^ α‖ ≤ (1/7 : ℝ) * ‖(n:ℝ) ^ (1/8:ℝ)‖ at he
    rw [Real.norm_of_nonneg hpow.le, Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at he
    dsimp [p]; rw [Real.rpow_neg hlog.le, ← one_div, div_le_div_iff₀ hs hpow]
    linarith
  have hbe := rrvWeakBinomialBE m (by exact_mod_cast hm') z
  apply le_trans (le_trans (by linarith : p ≤ 1 - cdf (gaussianReal 0 1) z - 7 / Real.sqrt (m:ℝ)) hbe)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  have hw' := (Finset.mem_filter.mp hw).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le ?_ hw'⟩
  change c * Real.sqrt ((m:ℝ) * L n) < z * Real.sqrt (m:ℝ)
  rw [Real.sqrt_mul hm'.le]
  dsimp [z]
  nlinarith [mul_lt_mul_of_pos_right hcd (mul_pos hs (Real.sqrt_pos.2 hLp))]

-- Select a logarithmic number of long blocks whose endpoints lie before the horizon.
private theorem rrvWeakBlockCount (q : ℕ) (hq : 2 ≤ q) (α : ℝ) (hα₀ : 0 < α) (hα : α < 1) :
    ∃ K : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ q^(2*K n) ≤ n ∧
      (n:ℝ)^(1/4:ℝ) ≤ (q^(K n):ℕ)) ∧
      Tendsto (fun n : ℕ => (1-(Real.log (n:ℝ))^(-α))^(K n)) atTop (𝓝 0) := by
  let L (n : ℕ) := Real.log (n : ℝ)
  let d := Real.log (q : ℝ)
  let K (n : ℕ) := ⌊L n / (2*d)⌋₊
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hd : 0 < d := Real.log_pos hq'
  have dh : 0 < 2*d := by positivity
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ L n / (4*d) ≤ (K n : ℝ) ∧
        (K n : ℝ) * (2*d) ≤ L n := by
    filter_upwards [hL.eventually_ge_atTop (4*d)] with n hn
    have hfloor := Nat.floor_le (show 0 ≤ L n / (2*d) by positivity)
    have hceil := Nat.lt_floor_add_one (L n / (2*d))
    change (K n : ℝ) ≤ L n / (2*d) at hfloor
    change L n / (2*d) < (K n : ℝ) + 1 at hceil
    have hf := (le_div_iff₀ dh).mp hfloor
    have hc := (div_lt_iff₀ dh).mp hceil
    have hK0 : 1 ≤ K n := by
      by_contra! h
      have : K n = 0 := by omega
      rw [this] at hc
      norm_num at hc
      linarith
    refine ⟨hK0, (div_le_iff₀ (show 0 < 4*d by positivity)).2 ?_, hf⟩
    nlinarith
  refine ⟨K, ?_, ?_⟩
  · filter_upwards [hK,eventually_ge_atTop 1] with n ⟨hK0,hKlo,hKhi⟩ hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hlog (k : ℕ) : Real.log ((q:ℝ)^k) = (k:ℝ)*d := Real.log_pow _ _
    refine ⟨hK0, ?_, ?_⟩
    · suffices h : (q:ℝ)^(2*K n) ≤ (n:ℝ) by exact_mod_cast h
      apply (Real.log_le_log_iff (by positivity) hn').1
      rw [hlog]
      push_cast
      dsimp [L] at hKhi
      linarith
    · push_cast
      apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn' _) (by positivity)).1
      rw [Real.log_rpow hn', hlog]
      have hlo := (div_le_iff₀ (show 0 < 4*d by positivity)).mp hKlo
      dsimp [L] at hlo
      linarith
  · have hpow : Tendsto (fun n : ℕ => (L n) ^ (1-α)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hα)).comp hL
    have hlim : Tendsto (fun n : ℕ => Real.exp (-((L n) ^ (1-α) / (4*d)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hpow.atTop_div_const (by positivity))
    apply squeeze_zero' (g := fun n : ℕ => Real.exp (-((L n) ^ (1-α) / (4*d)))) ?_ ?_ hlim
    · filter_upwards [hL.eventually_ge_atTop 1] with n hLn
      change 0 ≤ (1 - (L n)^(-α))^(K n)
      have hp : (L n)^(-α) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hLn (show -α ≤ 0 by linarith)
      positivity
    · filter_upwards [hL.eventually_ge_atTop 1,hK] with n hLn ⟨_,hKlo,_⟩
      let x := (L n)^(-α)
      have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
      have hx1 : x ≤ 1 := by
        simpa [x] using Real.rpow_le_rpow_of_exponent_le hLn (show -α ≤ 0 by linarith)
      have hmul : (L n)^(1-α) = L n * x := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith : 0 < L n), Real.rpow_one]
      change (1-x)^(K n) ≤ _
      calc
        _ ≤ (Real.exp (-x))^(K n) := pow_le_pow_left₀ (by linarith)
          (by linarith [Real.add_one_le_exp (-x)]) _
        _ = Real.exp (-((K n:ℝ)*x)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hmul]
          have h := mul_le_mul_of_nonneg_right hKlo hx.le
          linarith [show L n * x / (4*d) = (L n / (4*d))*x by ring]

-- Count words on disjoint coordinate blocks by multiplying their local counts.
private theorem rrvWeakBlockFactor {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (B : ι → Type*) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] (f : (Σ i, B i) ↪ α) (E : ∀ i, Finset (B i → Bool)) :
    ((Finset.univ.filter (fun w : α → Bool => ∀ i, (fun x : B i => w (f ⟨i,x⟩)) ∈ E i)).card : ℝ) /
      (2 : ℝ)^(Fintype.card α) = ∏ i, (((E i).card : ℝ) / (2 : ℝ)^(Fintype.card (B i))) := by
  classical
  let C := {a : α // a ∉ Set.range f}
  let split : (Σ i, B i) ⊕ C ≃ α :=
    ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl C)).trans (Equiv.sumCompl (· ∈ Set.range f))
  let e : (α → Bool) ≃ ((i : ι) → B i → Bool) × (C → Bool) :=
    (split.symm.arrowCongr (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.piCurry fun _ _ => Bool).prodCongr (Equiv.refl _)))
  have first (w : α → Bool) (i : ι) (x : B i) : (e w).1 i x = w (f ⟨i,x⟩) := rfl
  let words := Finset.univ.filter (fun w : α → Bool => ∀ i, (fun x : B i => w (f ⟨i,x⟩)) ∈ E i)
  have hc : words.card = ((Fintype.piFinset E) ×ˢ (Finset.univ : Finset (C → Bool))).card := by
    apply Finset.card_equiv e
    intro w
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, Fintype.mem_piFinset]
    rfl
  have hnum : (words.card : ℝ) = (∏ i, ((E i).card : ℝ)) * 2 ^ Fintype.card C := by
    exact_mod_cast (show words.card = (∏ i, (E i).card) * 2 ^ Fintype.card C by simpa using hc)
  have hden : (2 : ℝ) ^ Fintype.card α = (∏ i, (2 : ℝ) ^ Fintype.card (B i)) * 2 ^ Fintype.card C := by
    exact_mod_cast (show (2 : ℕ) ^ Fintype.card α = (∏ i, (2 : ℕ) ^ Fintype.card (B i)) * 2 ^ Fintype.card C by
      simpa using Fintype.card_congr e)
  change (words.card : ℝ) / _ = _
  rw [Finset.prod_div_distrib, hnum, hden, mul_div_mul_right _ _ (by positivity)]

private theorem rrvWeakGeometricProduct (n q K : ℕ) (hq : 2 ≤ q) (_hK : 1 ≤ K)
    (hEnd : q ^ (2*K) ≤ n) (b : ℝ) :
    (let S (w : Fin n → Bool) (j : Fin n) :=
       ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0
     ((Finset.univ.filter (fun w : Fin n → Bool =>
       ∀ t j k : Fin n, j.val + 1 = q ^ t.val → k.val + 1 = q ^ (t.val + 1) →
         S w k - S w j ≤ b * Real.sqrt (((k.val : ℝ) + 1) * Real.log (Real.log (n : ℝ))))).card : ℝ) /
       (2 : ℝ)^n) ≤
    ∏ i : Fin K,
      let m := q^(K + i.val)*(q-1)
      ((Finset.univ.filter (fun w : Fin m → Bool =>
        (∑ x : Fin m, if w x then (1 : ℝ) else -1) ≤
          b * Real.sqrt (((q^(K+i.val+1) : ℕ) : ℝ) * Real.log (Real.log (n:ℝ))))).card : ℝ) /
        (2 : ℝ)^m := by
  classical
  let A (i : Fin K) := q ^ (K + i.val)
  let Z (i : Fin K) := q ^ (K + i.val + 1)
  let m (i : Fin K) := A i * (q-1)
  have hq' : 0 < q := by omega
  have hA (i : Fin K) : 0 < A i := Nat.pow_pos hq'
  have hAZ (i : Fin K) : A i + m i = Z i := by
    dsimp [m,A,Z]
    rw [add_comm, ← Nat.mul_add_one, Nat.sub_add_cancel (by omega), pow_succ]
  have hend (i : Fin K) : Z i ≤ n :=
    (Nat.pow_le_pow_right hq' (by omega : K + i.val + 1 ≤ 2*K)).trans hEnd
  let atPos (i : Fin K) (x : Fin (m i)) : Fin n := ⟨A i + x.val, by
    have := x.isLt
    have := hAZ i
    have := hend i
    omega⟩
  have ordered (i j : Fin K) (h : i < j) : Z i ≤ A j :=
    Nat.pow_le_pow_right hq' (by have := Fin.lt_def.1 h; omega)
  let f : (Σ i, Fin (m i)) ↪ Fin n := ⟨fun p => atPos p.1 p.2, by
    rintro ⟨i,x⟩ ⟨j,y⟩ heq
    have hv := congrArg Fin.val heq
    change A i + x.val = A j + y.val at hv
    have hij : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · have := ordered i j hij
        have := hAZ i
        have := x.isLt
        omega
      · exact hij
      · have := ordered j i hij
        have := hAZ j
        have := y.isLt
        omega
    subst j
    have hxy : x = y := Fin.ext (by omega)
    subst y
    rfl⟩
  let E (i : Fin K) := Finset.univ.filter (fun w : Fin (m i) → Bool =>
    (∑ x, if w x then (1:ℝ) else -1) ≤ b * Real.sqrt ((Z i : ℝ) * Real.log (Real.log (n:ℝ))))
  have hfactor := rrvWeakBlockFactor (fun i : Fin K => Fin (m i)) f E
  simp only [Fintype.card_fin] at hfactor
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)) hfactor.le
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  let t : Fin n := ⟨K + i.val, (Nat.lt_pow_self (by omega : 1 < q)).trans_le
    ((Nat.pow_le_pow_right hq' (by omega : K+i.val ≤ 2*K)).trans hEnd)⟩
  let j : Fin n := ⟨A i - 1, by have := hA i; have := hAZ i; have := hend i; omega⟩
  let k : Fin n := ⟨Z i - 1, by have := hA i; have := hAZ i; have := hend i; omega⟩
  have hj : j.val + 1 = A i := by dsimp [j]; have := hA i; omega
  have hk : k.val + 1 = Z i := by dsimp [k]; have := hA i; have := hAZ i; omega
  have hw' := (Finset.mem_filter.mp hw).2 t j k hj hk
  let sign (v : Fin n) := if w v then (1 : ℝ) else -1
  change (∑ v, if v ≤ k then sign v else 0) - (∑ v, if v ≤ j then sign v else 0) ≤ _ at hw'
  have hk' : (k.val:ℝ) + 1 = Z i := by exact_mod_cast hk
  rw [hk', ← Finset.sum_sub_distrib] at hw'
  let I := Finset.univ.filter (fun v : Fin n => A i ≤ v.val ∧ v.val < Z i)
  have hdiff : (∑ v ∈ I, sign v) = ∑ v : Fin n, ((if v ≤ k then sign v else 0) -
      (if v ≤ j then sign v else 0)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Fin.le_iff_val_le_val]
    have hz := hAZ i
    split_ifs <;> first | omega | simp
  rw [← hdiff] at hw'
  refine le_trans (le_of_eq ?_) hw'
  change (∑ x : Fin (m i), sign (atPos i x)) = ∑ v ∈ I, sign v
  apply Finset.sum_bij (fun x _ => atPos i x)
  · intro x _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change A i ≤ A i + x.val ∧ A i + x.val < Z i
    have := hAZ i
    omega
  · intro x _ y _ heq
    apply Fin.ext
    have eq := congrArg Fin.val heq
    change A i + x.val = A i + y.val at eq
    omega
  · intro v hv
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hv).2
    have hm : v.val - A i < m i := by have := hAZ i; omega
    refine ⟨⟨v.val - A i, hm⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp [atPos]
    omega
  · intro _ _; rfl

-- Use the one-block lower bound and independence to force a large increment.
private theorem rrvWeakBlocks (b : ℝ) (hb : 0 < b)
    (hb₂ : b < Real.sqrt 2) (R : ℕ) :
    ∃ q : ℕ, max R 2 ≤ q ∧
      Tendsto (fun n : ℕ =>
        let S (w : Fin n → Bool) (j : Fin n) :=
          ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0
        ((Finset.univ.filter (fun w : Fin n → Bool =>
          ∀ t j k : Fin n, j.val + 1 = q ^ t.val → k.val + 1 = q ^ (t.val + 1) →
            S w k - S w j ≤ b * Real.sqrt (((k.val : ℝ) + 1) * Real.log (Real.log (n : ℝ))))).card : ℝ) /
          (2 : ℝ) ^ n) atTop (𝓝 0) := by
  classical
  let c := (b + Real.sqrt 2) / 2
  have hbc : b < c := by dsimp [c]; linarith
  have hc : 0 < c := hb.trans hbc
  have hc₂ : c < Real.sqrt 2 := by dsimp [c]; linarith
  have hgap : 0 < c^2 - b^2 := by nlinarith [mul_pos (sub_pos.mpr hbc) (add_pos hc hb)]
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (c^2 / (c^2 - b^2))
  let q := max (max R 2) q₀
  have hqR : max R 2 ≤ q := le_max_left ..
  have hq : 2 ≤ q := (le_max_right R 2).trans hqR
  have hq₀' : (q₀ : ℝ) ≤ q := by exact_mod_cast le_max_right (max R 2) q₀
  have hcoeff : b^2 * (q:ℝ) ≤ c^2 * ((q:ℝ)-1) := by
    have h := (div_le_iff₀ hgap).mp (hq₀.le.trans hq₀')
    linarith
  obtain ⟨α, hα0, hα1, hbin⟩ := rrvWeakBinLower c hc hc₂
  obtain ⟨K, hgrid, hrate⟩ := rrvWeakBlockCount q hq α hα0 hα1
  refine ⟨q, hqR, ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hrate
  have hcont : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hgrid, hbin, hcont.eventually_gt_atTop 0] with n hg hn hL
  let p := (Real.log (n:ℝ))^(-α)
  obtain ⟨hK, hend, hmin⟩ := hg
  refine (rrvWeakGeometricProduct n q (K n) hq hK hend b).trans ?_
  let len (i : Fin (K n)) := q^(K n+i.val)*(q-1)
  let endp (i : Fin (K n)) := q^(K n+i.val+1)
  let L := Real.log (Real.log (n:ℝ))
  let bad (i : Fin (K n)) := Finset.univ.filter (fun w : Fin (len i) → Bool =>
    (∑ j, if w j then (1:ℝ) else -1) ≤ b * Real.sqrt ((endp i : ℝ) * L))
  change (∏ i : Fin (K n), ((bad i).card : ℝ) / (2:ℝ)^(len i)) ≤ (1-p)^(K n)
  have hfactor (i : Fin (K n)) : ((bad i).card : ℝ) / (2:ℝ)^(len i) ≤ 1-p := by
    have hp' : 0 < q := by omega
    have hq₁ : 1 ≤ q-1 := by omega
    have hle : q^(K n) ≤ len i := by
      dsimp [len]
      calc
        _ ≤ q^(K n) * q^i.val := Nat.le_mul_of_pos_right _ (pow_pos hp' _)
        _ = q^(K n+i.val) := (pow_add ..).symm
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have hmm : (n:ℝ)^(1/4:ℝ) ≤ (len i:ℝ) := hmin.trans (by exact_mod_cast hle)
    have topLower := hn (len i) hmm
    let large (w : Fin (len i) → Bool) :=
      c * Real.sqrt ((len i:ℝ) * L) < ∑ j, if w j then (1:ℝ) else -1
    change p ≤ ((Finset.univ.filter large).card : ℝ) / (2:ℝ)^(len i) at topLower
    have hrescale : b * Real.sqrt ((endp i : ℝ) * L) ≤ c * Real.sqrt ((len i : ℝ) * L) := by
      have hE : (endp i : ℝ) = ((q:ℝ) ^ (K n+i.val))*q := by simp [endp, pow_succ]
      have hlen : (len i : ℝ) = ((q:ℝ) ^ (K n+i.val))*((q:ℝ)-1) := by
        simp [len, Nat.cast_sub (by omega : 1 ≤ q)]
      have hL₀ : 0 ≤ L := hL.le
      have hscale := mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) (K n+i.val)) hL₀)
      have hsq : (b * Real.sqrt ((endp i:ℝ) * L))^2 ≤ (c * Real.sqrt ((len i:ℝ) * L))^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hE, hlen]
        linarith only [hscale]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hsub : bad i ⊆ Finset.univ.filter (fun w => ¬large w) := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr ((Finset.mem_filter.mp hw).2.trans hrescale)⟩
    have hpartition := Finset.card_filter_add_card_filter_not (s := Finset.univ) large
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpartition
    have hc' : (Finset.univ.filter large).card + (bad i).card ≤ 2 ^ len i := by
      rw [← hpartition]
      exact Nat.add_le_add_left (Finset.card_le_card hsub) _
    have hcR : ((Finset.univ.filter large).card : ℝ) + ((bad i).card : ℝ) ≤ (2:ℝ)^len i := by
      exact_mod_cast hc'
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^len i)).mpr
    linarith [(le_div_iff₀ (by positivity : 0 < (2:ℝ)^len i)).mp topLower]
  calc
    _ ≤ ∏ _ : Fin (K n), (1-p) := Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hfactor i)
    _ = _ := by simp

-- Control the starting value of that increment by applying the upper tail to the reflected walk.
private theorem rrvWeakLower (a : ℝ) (ha0 : 0 < a) (ha : a < Real.sqrt 2) :
    Tendsto (fun n : ℕ =>
      let M (w : Fin n → Bool) := ⨆ j : Fin n,
        (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) /
          Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
      ((Finset.univ.filter (fun w : Fin n → Bool => M w ≤ a)).card : ℝ) /
        (2 : ℝ) ^ n) atTop (𝓝 0) := by
  classical
  let b := (a + Real.sqrt 2) / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb₂ : b < Real.sqrt 2 := by dsimp [b]; linarith
  have hgap : 0 < b - a := sub_pos.mpr hab
  obtain ⟨R, hR⟩ := exists_nat_gt ((2 / (b-a)) ^ 2)
  obtain ⟨q, hq, hblocks⟩ :=
    rrvWeakBlocks b (ha0.trans hab) hb₂ R
  have hRq : (R : ℝ) ≤ q := by exact_mod_cast (le_max_left R 2).trans hq
  have hconst : 2 ≤ (b-a) * Real.sqrt q := by
    have h := Real.sqrt_le_sqrt (hR.le.trans hRq)
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / (b - a))] at h
    linarith [(div_le_iff₀ hgap).mp h]
  let S {n : ℕ} (w : Fin n → Bool) (j : Fin n) : ℝ :=
    ∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0
  let D {n : ℕ} (j : Fin n) := Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
  let M {n : ℕ} (w : Fin n → Bool) := ⨆ j : Fin n, S w j / D j
  let flip {n : ℕ} (w : Fin n → Bool) (i : Fin n) := !(w i)
  let upper (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => 2 ≤ M w)
  let reflected (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => 2 ≤ M (flip w))
  let low (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => M w ≤ a)
  let small (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool =>
    ∀ t j k : Fin n, j.val+1 = q ^ t.val → k.val+1 = q ^ (t.val+1) →
      S w k - S w j ≤ b * D k)
  change Tendsto (fun n : ℕ => ((low n).card : ℝ) / (2 : ℝ)^n) atTop (𝓝 0)
  change Tendsto (fun n : ℕ => ((small n).card : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) at hblocks
  have hu := rrvWeakUpper 2 (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  change Tendsto (fun n : ℕ => ((upper n).card : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) at hu
  have hflip {n : ℕ} : Function.Involutive (@flip n) := by
    intro w; funext i; simp [flip]
  have href (n : ℕ) : (reflected n).card = (upper n).card := by
    apply Finset.card_bijective (@flip n) hflip.bijective
    intro w
    simp [reflected, upper]
  have hneg {n : ℕ} (w : Fin n → Bool) (j : Fin n) : S (flip w) j = -S w j := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ≤ j <;> cases hw : w i <;> simp [flip, h, hw]
  have hmax {n : ℕ} (w : Fin n → Bool) (j : Fin n) : S w j / D j ≤ M w :=
    le_ciSup (Set.finite_range (fun k : Fin n => S w k / D k)).bddAbove j
  have hcont : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (by simpa using hu.add hblocks)
  filter_upwards [hcont.eventually_gt_atTop 0] with n hL
  have hD (j : Fin n) : 0 < D j := by dsimp [D]; positivity
  have hsubset : low n ⊆ reflected n ∪ small n := by
    intro w hw
    by_cases hu' : 2 ≤ M (flip w)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro t j k hj hk
    have hkq : k.val+1 = (j.val+1)*q := by rw [hk, hj, pow_succ]
    have hkq' : (k.val : ℝ)+1 = ((j.val : ℝ)+1)*q := by exact_mod_cast hkq
    have hDq : D k = D j * Real.sqrt q := by
      dsimp [D]
      rw [hkq', mul_right_comm (((j.val : ℝ) + 1)) (q : ℝ), Real.sqrt_mul (by positivity)]
    have hnegj := (div_le_iff₀ (hD j)).mp ((hmax (flip w) j).trans (le_of_not_ge hu'))
    rw [hneg] at hnegj
    have hposk := (div_le_iff₀ (hD k)).mp ((hmax w k).trans (Finset.mem_filter.mp hw).2)
    have hmul := mul_le_mul_of_nonneg_right hconst (hD j).le
    rw [hDq] at hposk ⊢
    nlinarith
  have hc := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
  rw [href] at hc
  have hc' : ((low n).card : ℝ) ≤ ((upper n).card : ℝ) + ((small n).card : ℝ) := by exact_mod_cast hc
  simpa [add_div] using div_le_div_of_nonneg_right hc' (by positivity : (0 : ℝ) ≤ 2^n)

-- Combine the upper and lower tails at the desired tolerance.
theorem solution (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      let M (w : Fin n → Bool) := ⨆ j : Fin n,
        (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) /
          Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
      ((Finset.univ.filter (fun w : Fin n → Bool => ε ≤ |M w - Real.sqrt 2|)).card : ℝ) /
        (2 : ℝ) ^ n) atTop (𝓝 0) := by
  classical
  let a := max (Real.sqrt 2 / 2) (Real.sqrt 2 - ε)
  let b := Real.sqrt 2 + ε
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ha₀ : 0 < a := lt_of_lt_of_le (by linarith : 0 < Real.sqrt 2 / 2) (le_max_left ..)
  have ha : a < Real.sqrt 2 := max_lt (by linarith) (by linarith)
  have hb : Real.sqrt 2 < b := by dsimp [b]; linarith
  let M {n : ℕ} (w : Fin n → Bool) := ⨆ j : Fin n,
    (∑ i : Fin n, if i ≤ j then (if w i then (1 : ℝ) else -1) else 0) /
      Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ)))
  let lower (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => M w ≤ a)
  let upper (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => b ≤ M w)
  let bad (n : ℕ) := Finset.univ.filter (fun w : Fin n → Bool => ε ≤ |M w - Real.sqrt 2|)
  have hlow : Tendsto (fun n => ((lower n).card : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) :=
    rrvWeakLower a ha₀ ha
  have hupp : Tendsto (fun n => ((upper n).card : ℝ) / (2 : ℝ)^n) atTop (𝓝 0) :=
    rrvWeakUpper b hb
  change Tendsto (fun n => ((bad n).card : ℝ) / (2 : ℝ)^n) atTop (𝓝 0)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using hlow.add hupp)
  have hsub : bad n ⊆ lower n ∪ upper n := by
    intro w hw
    have hdev := (Finset.mem_filter.mp hw).2
    change ε ≤ |M w - Real.sqrt 2| at hdev
    apply Finset.mem_union.mpr
    by_cases hwlow : M w ≤ a
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwlow⟩)
    · apply Or.inr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hleft : Real.sqrt 2 - ε ≤ a := le_max_right ..
      by_contra! hbelow
      exact (not_lt_of_ge hdev) (abs_lt.mpr ⟨by linarith, by dsimp [b] at hbelow; linarith⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change ((bad n).card : ℝ) / (2 : ℝ)^n ≤
    ((lower n).card : ℝ) / (2 : ℝ)^n + ((upper n).card : ℝ) / (2 : ℝ)^n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
