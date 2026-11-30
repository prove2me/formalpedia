-- Prove2me | solution 1 for ProcessingNetworks.FluidStability.fluid_limit_F_T_equivalence_pos
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T12:29:11.123754+00:00
-- url     : https://prove2.me/submissions/ef0dbcdc-f986-41c5-a050-f85404969878

import Mathlib
import Definitions.hex_85.hex_0e.Def_ProcessingNetworks_FluidStability_SPNProcessFamily

set_option autoImplicit false

namespace ProcessingNetworks.FluidStability

open MeasureTheory ProbabilityTheory Filter Topology ProcessingNetworks.Stability

-- The elementary finite-sum and finite-pool estimates are adapted from Shuze Chen's
-- accepted corrected FCFS proof (Prove2Me e57b19c7-3564-42e3-9663-fed6ff5318e8).
private lemma fcfs_lin_bound {e : ℕ → ℝ} (he : Tendsto (fun k : ℕ => e k / k) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ k : ℕ, |e k| ≤ ε * k + C := by
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp he) ε hε
  refine ⟨∑ k ∈ Finset.range (K+1), |e k|, fun k => ?_⟩
  have hC : 0 ≤ ∑ k ∈ Finset.range (K+1), |e k| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hk : k ≤ K
  · have : |e k| ≤ ∑ k ∈ Finset.range (K+1), |e k| :=
      Finset.single_le_sum (f := fun k => |e k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have : 0 ≤ ε * k := by positivity
    linarith
  · push Not at hk
    have h1 := hK k hk.le
    rw [Real.dist_eq, sub_zero] at h1
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos] at h1
    linarith


/-- finite-index supremum in `ℝ` written as an `iSup` over `ℕ`. -/
private lemma fcfs_biSup_eq (f : ℕ → ℝ) (n : ℕ) :
    (⨆ k ∈ Finset.range n, f k) = ⨆ k : ℕ, (if k < n then f k else 0) := by
  congr 1; ext k
  by_cases hk : k < n
  · rw [if_pos hk, ciSup_pos (Finset.mem_range.mpr hk)]
  · rw [if_neg hk, ciSup_neg (by simpa using hk), Real.sSup_empty]

private lemma fcfs_biSup_bdd (f : ℕ → ℝ) (n : ℕ) :
    BddAbove (Set.range fun k : ℕ => (if k < n then f k else 0)) := by
  refine ⟨∑ j ∈ Finset.range n, |f j|, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h0 : 0 ≤ ∑ j ∈ Finset.range n, |f j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hk : k < n
  · simp only [if_pos hk]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk))
  · simp only [if_neg hk]; exact h0

private lemma fcfs_biSup_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ ⨆ k ∈ Finset.range n, f k := by
  rw [fcfs_biSup_eq]
  exact le_ciSup_of_le (fcfs_biSup_bdd f n) n (by simp)

private lemma fcfs_le_biSup (f : ℕ → ℝ) {n k : ℕ} (hk : k < n) : f k ≤ ⨆ k ∈ Finset.range n, f k := by
  rw [fcfs_biSup_eq]
  exact le_ciSup_of_le (fcfs_biSup_bdd f n) k (by simp [hk])

private lemma fcfs_biSup_le (f : ℕ → ℝ) (n : ℕ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k < n, f k ≤ M) :
    (⨆ k ∈ Finset.range n, f k) ≤ M := by
  rw [fcfs_biSup_eq]
  apply ciSup_le
  intro k
  by_cases hk : k < n
  · simp only [if_pos hk]; exact hM k hk
  · simp only [if_neg hk]; exact hM0

lemma fcfs_sum_delayedTerm_split {Ω : Type*} {I J : ℕ} {β : Type*} [AddCommMonoid β]
    (N0 : Fin J → ℕ) (Psi : Fin J → ℕ → Ω → ℝ × (Fin I → ℕ)) (v : Fin J → ℕ → Ω → ℝ)
    (φ : Fin J → ℕ → Ω → Fin I → ℕ) (j : Fin J) (ω : Ω) (g : ℝ × (Fin I → ℕ) → β) (n : ℕ) :
    ∑ k ∈ Finset.range n, g (delayedTerm N0 Psi v φ j k ω) =
      ∑ k ∈ Finset.range (min n (N0 j)), g (Psi j k ω) +
      ∑ ℓ ∈ Finset.range (n - N0 j), g (v j ℓ ω, φ j ℓ ω) := by
  have hn : n = min n (N0 j) + (n - N0 j) := by omega
  conv_lhs => rw [hn]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_range] at hk
    simp [delayedTerm, show k < N0 j by omega]
  · apply Finset.sum_congr rfl; intro k hk
    simp only [Finset.mem_range] at hk
    have h1 : ¬ (min n (N0 j) + k < N0 j) := by omega
    have h2 : min n (N0 j) + k - N0 j = k := by omega
    simp only [delayedTerm, h1, if_false, h2]


section
variable {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K} {dat : FluidEquationData I J K}
    {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ} {φ : Fin J → ℕ → Ω → Fin I → ℕ}

/-- The pool bound at a fixed sample point. -/
noncomputable def servicePoolBound (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) : ℝ :=
  ∑ p ∈ fam.pool, (|(p ω).1| + ∑ i, ((p ω).2 i : ℝ))

lemma servicePoolBound_nonneg (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) : 0 ≤ servicePoolBound fam ω :=
  Finset.sum_nonneg (fun p _ => add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)))

lemma psi_le_servicePoolBound (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) (y : Xstate) (j : Fin J)
    (k : ℕ) (hk : k < (Mrep.f y).1 j) :
    |(fam.Psi y j k ω).1| ≤ servicePoolBound fam ω ∧
      ∀ i, ((fam.Psi y j k ω).2 i : ℝ) ≤ servicePoolBound fam ω := by
  have hmem := fam.Psi_mem_pool y j k hk
  have hle : |(fam.Psi y j k ω).1| + ∑ i, ((fam.Psi y j k ω).2 i : ℝ) ≤ servicePoolBound fam ω :=
    Finset.single_le_sum (f := fun p : Ω → ℝ × (Fin I → ℕ) => |(p ω).1| + ∑ i, ((p ω).2 i : ℝ))
      (fun p _ => add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _))) hmem
  have hs0 : 0 ≤ ∑ i, ((fam.Psi y j k ω).2 i : ℝ) :=
    Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  refine ⟨by linarith [abs_nonneg (fam.Psi y j k ω).1], fun i => ?_⟩
  have : ((fam.Psi y j k ω).2 i : ℝ) ≤ ∑ i, ((fam.Psi y j k ω).2 i : ℝ) :=
    Finset.single_le_sum (f := fun i => ((fam.Psi y j k ω).2 i : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  linarith [abs_nonneg (fam.Psi y j k ω).1]

lemma N0_le_kappa (fam : SPNProcessFamily Mrep sd dat E v φ) {κ : ℕ}
    (hκ : ∀ x (t : ℝ) ω j, fam.Nx x t ω j ≤ κ) (ω : Ω) (y : Xstate) (j : Fin J) :
    (Mrep.f y).1 j ≤ κ := by
  have h := (fam.relations y).N_init ω
  have := hκ y 0 ω j
  rw [h] at this
  exact this

private theorem service_walk_affine_bound (fam : SPNProcessFamily Mrep sd dat E v φ)
    (ω : Ω) (j : Fin J) (m : ℝ)
    (h215 : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 m))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Xstate) (n : ℕ), |spnV fam x j n ω - m * n| ≤ ε * n + C := by
  let V (k : ℕ) := ∑ ℓ ∈ Finset.range k, v j ℓ ω
  have hcenter : Tendsto (fun n : ℕ => (V n - m*n)/n) atTop (𝓝 0) := by
    have h := h215.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => m) atTop (𝓝 m))
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change V n / n - m = (V n - m*n) / n
    rw [sub_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hn.ne')]
  obtain ⟨C,hC⟩ := fcfs_lin_bound hcenter hε
  obtain ⟨κ,hκ⟩ := fam.service_bound
  let P := servicePoolBound fam ω
  have hP : 0 ≤ P := servicePoolBound_nonneg fam ω
  refine ⟨max 0 C + (κ:ℝ)*(P+|m|),by positivity,?_⟩
  intro x n
  let d := (Mrep.f x).1 j
  have hd := N0_le_kappa fam hκ ω x j
  let A := ∑ k ∈ Finset.range (min n d), (fam.Psi x j k ω).1
  have hA : |A| ≤ (κ:ℝ)*P := by
    calc
      _ ≤ ∑ k ∈ Finset.range (min n d), |(fam.Psi x j k ω).1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (min n d), P := Finset.sum_le_sum (fun k hk =>
        (psi_le_servicePoolBound fam ω x j k (lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_right _ _))).1)
      _ = (min n d : ℕ) * P := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((min_le_right _ _).trans hd)) hP
  have he : spnV fam x j n ω = A+V (n-d) := by
    unfold spnV delayedWalk
    rw [fcfs_sum_delayedTerm_split (Mrep.f x).1 (fam.Psi x) v φ j ω Prod.fst n]
  have hdn : (min n d : ℕ) + (n-d) = n := by omega
  have hdc : ((min n d : ℕ):ℝ) + ((n-d:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast hdn
  have hlin : |V (n-d)-m*((n-d:ℕ):ℝ)| ≤ ε*n+max 0 C := by
    exact (hC (n-d)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le _ _)) hε.le) (le_max_right _ _))
  have hb : |m*((min n d:ℕ):ℝ)| ≤ |m| *(κ:ℝ) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ((min n d:ℕ):ℝ) from Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((min_le_right _ _).trans hd)) (abs_nonneg _)
  rw [he,show A+V (n-d)-m*n = (A + (V (n-d)-m*((n-d:ℕ):ℝ))) - m*((min n d:ℕ):ℝ) by
    rw [← hdc]; ring]
  calc
    _ ≤ |A + (V (n-d)-m*((n-d:ℕ):ℝ))| + |m*((min n d:ℕ):ℝ)| := abs_sub _ _
    _ ≤ ((κ:ℝ)*P+(ε*n+max 0 C))+(|m| * (κ:ℝ)) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hA hlin)) hb
    _ = _ := by ring

private theorem service_max_affine_bound (fam : SPNProcessFamily Mrep sd dat E v φ)
    (ω : Ω) (j : Fin J)
    (h638 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Xstate) (n : ℕ),
      0 ≤ delayedMax (Mrep.f x).1 (fam.Psi x) v φ j n ω ∧
      delayedMax (Mrep.f x).1 (fam.Psi x) v φ j n ω ≤ ε*n+C := by
  let Mv (n : ℕ) := ⨆ ℓ ∈ Finset.range n, v j ℓ ω
  have hm : Tendsto (fun n : ℕ => Mv n / n) atTop (𝓝 0) := by
    simpa only [Mv, inv_mul_eq_div] using h638
  obtain ⟨C,hC⟩ := fcfs_lin_bound hm hε
  let P := servicePoolBound fam ω
  have hP : 0 ≤ P := servicePoolBound_nonneg fam ω
  refine ⟨max 0 C+P,by positivity,fun x n => ⟨fcfs_biSup_nonneg _ _,?_⟩⟩
  unfold delayedMax
  apply fcfs_biSup_le _ _ (by positivity)
  intro k hk
  unfold delayedTerm
  split_ifs with h
  · have hh := (psi_le_servicePoolBound fam ω x j k h).1
    have hδ : 0 ≤ ε*(n:ℝ) := by positivity
    linarith [le_abs_self (fam.Psi x j k ω).1,le_max_left (0:ℝ) C]
  · have hL : v j (k-(Mrep.f x).1 j) ω ≤ Mv n :=
      fcfs_le_biSup (fun l => v j l ω) ((Nat.sub_le _ _).trans_lt hk)
    linarith [le_abs_self (Mv n),hC n,le_max_right (0:ℝ) C]

private theorem effort_completion_affine_error (fam : SPNProcessFamily Mrep sd dat E v φ)
    (ω : Ω) (j : Fin J) (m : ℝ) (hm : 0 < m)
    (h215 : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 m))
    (h638 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Xstate) (t : ℝ), 0 ≤ t →
      |fam.T x t ω j - m*(fam.F x t ω j:ℝ)| ≤ ε*(fam.F x t ω j:ℝ)+C := by
  obtain ⟨κ,hκ⟩ := fam.service_bound
  let e := ε / ((κ:ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e*((κ:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  have heε : e ≤ ε := by nlinarith [show 0 ≤ e*(κ:ℝ) by positivity]
  obtain ⟨A,hA,hV⟩ := service_walk_affine_bound fam ω j m h215 e he
  obtain ⟨B,hB,hM⟩ := service_max_affine_bound fam ω j h638 e he
  refine ⟨A + (κ:ℝ)*(m+e) + (κ:ℝ)*(e*(κ:ℝ)+B),by positivity,?_⟩
  intro x t ht
  let F := fam.F x t ω j
  let N := fam.Nx x t ω j
  let T := fam.T x t ω j
  have hN : (N:ℝ) ≤ κ := Nat.cast_le.2 (hκ x t ω j)
  have hNr : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hFr : 0 ≤ (F:ℝ) := Nat.cast_nonneg _
  have hbound := (fam.relations x).effort_completions t ω j ht
  change spnV fam x j F ω - (N:ℝ)*delayedMax (Mrep.f x).1 (fam.Psi x) v φ j (F+N) ω
      ≤ T ∧ T ≤ spnV fam x j (F+N) ω at hbound
  have hfirst := (abs_le.1 (hV x F)).1
  have hlast := (abs_le.1 (hV x (F+N))).2
  have hmax := (hM x (F+N)).2
  push_cast at hlast hmax
  have hc : (N:ℝ)*delayedMax (Mrep.f x).1 (fam.Psi x) v φ j (F+N) ω
      ≤ (κ:ℝ)*(e*((F:ℝ)+(κ:ℝ))+B) := by
    calc
      _ ≤ (N:ℝ)*(e*((F:ℝ)+(N:ℝ))+B) := mul_le_mul_of_nonneg_left hmax hNr
      _ ≤ _ := by gcongr
  have hidentity : e*(F:ℝ) + (κ:ℝ)*e*(F:ℝ) = ε*(F:ℝ) := by
    rw [← he']
    ring
  change |T - m*(F:ℝ)| ≤ ε*(F:ℝ) + _
  apply abs_le.2
  constructor
  · nlinarith only [hfirst,hc,hbound.1,hidentity,show 0 ≤ (κ:ℝ)*(m+e) by positivity]
  · have h₁ := mul_le_mul_of_nonneg_left hN (show 0 ≤ m+e by positivity)
    have h₂ := mul_le_mul_of_nonneg_right heε hFr
    nlinarith only [hlast,hbound.2,h₁,h₂,show 0 ≤ (κ:ℝ)*(e*(κ:ℝ)+B) by positivity]

/-- Lemma 6.8 with the positive service mean supplied by Assumption 2.1 of the book. -/
theorem scaled_completion_effort_error_tendsto_zero
    (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω) (j : Fin J)
    (hm : 0 < dat.m j)
    (h215 : Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (𝓝 (dat.m j)))
    (h638 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop (𝓝 0))
    (x : ℕ → Xstate) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n*t) ω j -
      dat.m j * ((r n)⁻¹ * (fam.F (x n) (r n*t) ω j : ℝ))) atTop (𝓝 0) := by
  let F (n : ℕ) := (fam.F (x n) (r n*t) ω j : ℝ)
  let T (n : ℕ) := fam.T (x n) (r n*t) ω j
  let m := dat.m j
  obtain ⟨k,hk⟩ := sd.A_col_nonzero j
  have hA : sd.A k j = 1 := hk
  have hcap (n : ℕ) (hn : 0 < r n) : T n ≤ sd.b k * (r n*t) := by
    rcases eq_or_lt_of_le ht with h|h
    · simpa [T,← h,(fam.relations (x n)).T_init ω]
    · have htime := mul_pos hn h
      have hTc := (fam.relations (x n)).T_capacity ω 0 (r n*t) k le_rfl htime
      have hT0 := (fam.relations (x n)).T_init ω
      rw [hT0] at hTc
      simp only [Pi.zero_apply,sub_zero] at hTc
      have hnon (l : Fin J) : 0 ≤ fam.T (x n) (r n*t) ω l := by
        have hh := (fam.relations (x n)).T_mono ω l htime.le
        simpa [hT0] using hh
      calc
        T n = sd.A k j * fam.T (x n) (r n*t) ω j := by simp [T,hA]
        _ ≤ ∑ l, sd.A k l * fam.T (x n) (r n*t) ω l :=
          Finset.single_le_sum (fun l _ => mul_nonneg
            (by rcases sd.A_binary k l with hl|hl <;> simp [hl]) (hnon l)) (Finset.mem_univ _)
        _ ≤ _ := hTc
  obtain ⟨C,hC,hE⟩ := effort_completion_affine_error fam ω j m hm h215 h638 (m/2) (by positivity)
  let B := (sd.b k*t+C)/(m/2)
  have hB : 0 ≤ B := div_nonneg (add_nonneg (mul_nonneg (sd.b_pos k).le ht) hC) (by positivity)
  have hFbound : ∀ᶠ n in atTop, F n / r n ≤ B := by
    filter_upwards [hr.eventually_ge_atTop 1] with n hn
    have hr' : 0 < r n := zero_lt_one.trans_le hn
    have hbig := (abs_le.1 (hE (x n) (r n*t) (mul_nonneg hr'.le ht))).1
    change -((m/2)*F n+C) ≤ T n-m*F n at hbig
    apply (div_le_iff₀ hr').2
    have hC' := mul_le_mul_of_nonneg_left hn hC
    have h₁ : (m/2)*F n ≤ (sd.b k*t+C)*r n := by nlinarith [hcap n hr']
    have hB' : (m/2)*B = sd.b k*t+C := by
      dsimp [B]
      exact mul_div_cancel₀ _ (show (m/2:ℝ) ≠ 0 by positivity)
    apply (mul_le_mul_iff_right₀ (show 0 < m/2 by positivity)).1
    nlinarith only [h₁,congrArg (fun y => y * r n) hB']
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε/(2*(B+1))
  have he : 0 < e := by dsimp [e]; positivity
  have heB : e*B ≤ ε/2 := by
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 2*(B+1) by positivity)).2
    nlinarith
  obtain ⟨D,hD,herr⟩ := effort_completion_affine_error fam ω j m hm h215 h638 e he
  filter_upwards [hFbound,hr.eventually_gt_atTop (2*D/ε+1)] with n hF hn
  have hLo : 0 ≤ 2*D/ε := by positivity
  have hr' : 0 < r n := by linarith
  have h := herr (x n) (r n*t) (mul_nonneg hr'.le ht)
  change |T n-m*F n| ≤ e*F n+D at h
  rw [Real.dist_eq,sub_zero]
  change |(r n)⁻¹*T n-m*((r n)⁻¹*F n)| < ε
  rw [show (r n)⁻¹*T n-m*((r n)⁻¹*F n) = (T n-m*F n)/r n by ring,
    abs_div,abs_of_pos hr']
  have hD' : D / r n < ε/2 := by
    apply (div_lt_iff₀ hr').2
    have hh : 2*D < r n*ε := (div_lt_iff₀ hε).1 ((lt_add_one _).trans hn)
    linarith
  calc
    _ ≤ (e*F n+D)/r n := div_le_div_of_nonneg_right h hr'.le
    _ = e*(F n/r n)+D/r n := by rw [add_div,mul_div_assoc]
    _ < ε := by linarith [(mul_le_mul_of_nonneg_left hF he.le).trans heB]

end

end ProcessingNetworks.FluidStability

open ProcessingNetworks.FluidStability ProcessingNetworks.Stability MeasureTheory ProbabilityTheory Filter Topology

/-- Lemma 6.8 with positive service means, Dai & Harrison p. 116 (PDF p. 132): fix `ω` at which the SLLN (2.15) for service
times and the negligibility condition (6.38) both hold. For an arbitrary sequence of initial
states `{xₙ}` and an arbitrary sequence of scaling parameters `{rₙ} ⊂ ℝ_{≥0}` with `rₙ → ∞`, and
each `t ≥ 0`: `lim_{n→∞} (1/rₙ) F^{xₙ}_j(rₙt,ω)` exists iff `lim_{n→∞} (1/rₙ) T^{xₙ}_j(rₙt,ω)`
exists (6.41)-(6.42); furthermore, denoting by `F̂_j(t)`, `T̂_j(t)` the limits when they exist,
`m_j F̂_j(t) = T̂_j(t)` (6.43). -/
theorem solution
    {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K}
    {dat : FluidEquationData I J K} {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ}
    {φ : Fin J → ℕ → Ω → Fin I → ℕ} (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω)
    (hm : ∀ j, 0 < dat.m j)
    (h215 :
      ∀ j, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (nhds (dat.m j)))
    (h638 :
      ∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop
        (nhds 0))
    (x : ℕ → Xstate) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (t : ℝ) (ht : 0 ≤ t) (j : Fin J) :
    ((∃ Fhj : ℝ, Tendsto (fun n => (r n)⁻¹ * (fam.F (x n) (r n * t) ω j : ℝ)) atTop (nhds Fhj)) ↔
     (∃ Thj : ℝ, Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n * t) ω j) atTop (nhds Thj))) ∧
    (∀ Fhj Thj : ℝ,
      Tendsto (fun n => (r n)⁻¹ * (fam.F (x n) (r n * t) ω j : ℝ)) atTop (nhds Fhj) →
      Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n * t) ω j) atTop (nhds Thj) →
      dat.m j * Fhj = Thj) := by
  let F (n : ℕ) := (r n)⁻¹ * (fam.F (x n) (r n*t) ω j:ℝ)
  let T (n : ℕ) := (r n)⁻¹ * fam.T (x n) (r n*t) ω j
  let m := dat.m j
  have hErr : Tendsto (fun n => T n-m*F n) atTop (nhds 0) :=
    scaled_completion_effort_error_tendsto_zero fam ω j (hm j) (h215 j) (h638 j) x r hr t ht
  change ((∃ f : ℝ, Tendsto F atTop (nhds f)) ↔ (∃ e : ℝ, Tendsto T atTop (nhds e))) ∧
    ∀ (f e : ℝ), Tendsto F atTop (nhds f) → Tendsto T atTop (nhds e) → m*f=e
  have hTF {f : ℝ} (h : Tendsto F atTop (nhds f)) : Tendsto T atTop (nhds (m*f)) := by
    have hh := hErr.add (h.const_mul m)
    rw [zero_add] at hh
    exact hh.congr' (Eventually.of_forall (fun n => sub_add_cancel _ _))
  refine ⟨⟨fun ⟨f,h⟩ => ⟨m*f,hTF h⟩, fun ⟨e,h⟩ => ⟨e/m,?_⟩⟩,
    fun f e hf he => tendsto_nhds_unique (hTF hf) he⟩
  have hh := h.sub hErr
  rw [sub_zero] at hh
  apply (hh.div_const m).congr'
  filter_upwards with n
  change (T n-(T n-m*F n))/m = F n
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (hm j).ne']


