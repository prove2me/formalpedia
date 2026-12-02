-- Prove2me | solution 1 for PeriodicMAB.Upper.epsTilde_sup_tail_grid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:44:53.023218+00:00
-- url     : https://prove2.me/submissions/1c722a39-1366-4287-afb2-ae37ac6796da

import Mathlib
import Definitions.hex_16.hex_be.Def_PeriodicMAB_Upper_Model
import Definitions.hex_81.hex_a6.Def_PeriodicMAB_Upper_Spectral

open Finset

namespace PeriodicMAB.Upper.GridAux

/-- `e(t) = exp(2πit)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 * (Real.pi : ℂ) * Complex.I * t) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_ee (t : ℝ) : (starRingEnd ℂ) (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee; rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma ee_zero : ee 0 = 1 := by simp [ee]

/-- Orthogonality of the `M`-th roots of unity. -/
lemma sum_ee_int (M : ℕ) (hM : 0 < M) (k : ℤ) (hk : |k| < M) :
    ∑ j ∈ range M, ee (k * j / M) = if k = 0 then (M : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [ee_zero]
  · set ζ := ee (k / M) with hζdef
    have hpow : ∀ j : ℕ, ee (k * j / M) = ζ ^ j := by
      intro j; simp only [ζ, ee]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hζM : ζ ^ M = 1 := by
      rw [← hpow M]
      have : (k : ℝ) * M / M = k := by field_simp
      rw [this]; exact ee_int k
    have hζ1 : ζ ≠ 1 := by
      intro h1
      simp only [ζ, ee] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨N, hN⟩ := h1
      have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (((k : ℝ) / M : ℝ) : ℂ) = ((N : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hne
        rw [hN]; push_cast; ring
      have h3 : (k : ℝ) / M = N := by exact_mod_cast h2
      have h4 : |(k : ℝ)| < M := by exact_mod_cast hk
      have h5 : |(N : ℝ)| < 1 := by
        rw [← h3, abs_div, abs_of_pos hMpos, div_lt_one hMpos]; exact h4
      have h6 : N = 0 := by
        have : |N| < 1 := by exact_mod_cast h5
        exact Int.abs_lt_one_iff.mp this
      rw [h6] at h3
      simp at h3
      rcases h3 with h3 | h3
      · exact h (by exact_mod_cast h3)
      · omega
    rw [geom_sum_eq hζ1, hζM, sub_self, zero_div]

/-- The one-sided trigonometric polynomial `P(v) = ∑_{i<n} c_i e(-iv)`. -/
noncomputable def poly (c : ℕ → ℂ) (n : ℕ) (v : ℝ) : ℂ := ∑ i ∈ range n, c i * ee (-(v * i))

/-- Dirichlet kernel `D_L(φ) = ∑_{x<L} e(xφ)`. -/
noncomputable def dir (L : ℕ) (φ : ℝ) : ℂ := ∑ x ∈ range L, ee (x * φ)

lemma conj_dir (L : ℕ) (φ : ℝ) :
    (starRingEnd ℂ) (dir L φ) = ∑ y ∈ range L, ee (-(y * φ)) := by
  simp [dir, map_sum, conj_ee]

/-- The inner orthogonality evaluation used twice below. -/
lemma sum_ee_shift (M : ℕ) (hM : 0 < M) (v : ℝ) (k : ℤ) (hk : |k| < M) :
    ∑ j ∈ range M, ee (k * ((j : ℝ) / M - v)) =
      if k = 0 then (M : ℂ) else 0 := by
  have : ∀ j : ℕ, ee (k * ((j : ℝ) / M - v)) = ee (-(k * v)) * ee (k * j / M) := by
    intro j; rw [← ee_add]; congr 1; ring
  simp_rw [this, ← Finset.mul_sum, sum_ee_int M hM k hk]
  split_ifs with h
  · subst h; simp [ee_zero]
  · simp

/-- Discrete Parseval for the Dirichlet kernel. -/
lemma parseval_dir (M L : ℕ) (hM : 0 < M) (hL : L ≤ M) (v : ℝ) :
    ∑ j ∈ range M, ‖dir L ((j : ℝ) / M - v)‖ ^ 2 = (M : ℝ) * L := by
  have key : ∑ j ∈ range M, (dir L ((j : ℝ) / M - v) * (starRingEnd ℂ) (dir L ((j : ℝ) / M - v)))
      = (M : ℂ) * L := by
    simp_rw [conj_dir, dir, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ x ∈ range L, ∑ j ∈ range M, ∑ y ∈ range L,
        ee (x * ((j : ℝ) / M - v)) * ee (-(y * ((j : ℝ) / M - v)))
        = ∑ y ∈ range L, if x = y then (M : ℂ) else 0 := by
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      have hxy : |((x : ℤ) - y)| < M := by
        simp only [Finset.mem_range] at hx hy
        rw [abs_lt]; constructor <;> omega
      have e1 : ∑ j ∈ range M, ee (x * ((j : ℝ) / M - v)) * ee (-(y * ((j : ℝ) / M - v)))
          = ∑ j ∈ range M, ee (((x : ℤ) - y : ℤ) * ((j : ℝ) / M - v)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← ee_add]; congr 1; push_cast; ring
      rw [e1, sum_ee_shift M hM v ((x : ℤ) - y) hxy]
      simp [sub_eq_zero]
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_ite_of_true (fun x hx => Finset.mem_range.mp hx)]
    simp [mul_comm]
  have h2 : ∀ j ∈ range M, (dir L ((j : ℝ) / M - v) * (starRingEnd ℂ) (dir L ((j : ℝ) / M - v)))
      = ((‖dir L ((j : ℝ) / M - v)‖ ^ 2 : ℝ) : ℂ) := by
    intro j _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl h2] at key
  exact_mod_cast key


lemma triple_sum {ι κ ρ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset ρ)
    (f : ι → ℂ) (g : κ → ℂ) (h : ρ → ℂ) :
    (∑ i ∈ s, f i) * (∑ x ∈ t, g x) * (∑ y ∈ u, h y) =
      ∑ i ∈ s, ∑ x ∈ t, ∑ y ∈ u, f i * g x * h y := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]

/-- The interpolation identity: `a M P(v) = ∑_j P(j/M) D_M(j/M - v) conj(D_a(j/M - v))`,
`a = M - n + 1`. -/
lemma interp_identity (n M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (c : ℕ → ℂ) (v : ℝ) :
    ((M - n + 1 : ℕ) : ℂ) * M * poly c n v =
      ∑ j ∈ range M, poly c n ((j : ℝ) / M) * dir M ((j : ℝ) / M - v) *
        (starRingEnd ℂ) (dir (M - n + 1) ((j : ℝ) / M - v)) := by
  have hM0 : 0 < M := by omega
  simp_rw [conj_dir, poly, dir, triple_sum]
  -- move the sum over `j` innermost
  rw [Finset.sum_comm]
  have step : ∀ i ∈ range n, ∑ j ∈ range M, ∑ x ∈ range M, ∑ y ∈ range (M - n + 1),
      c i * ee (-((j : ℝ) / M * i)) * ee (x * ((j : ℝ) / M - v)) *
        ee (-(y * ((j : ℝ) / M - v)))
      = ((M - n + 1 : ℕ) : ℂ) * M * (c i * ee (-(v * i))) := by
    intro i hi
    rw [Finset.sum_comm]
    have inner : ∀ x ∈ range M, ∑ j ∈ range M, ∑ y ∈ range (M - n + 1),
        c i * ee (-((j : ℝ) / M * i)) * ee (x * ((j : ℝ) / M - v)) *
          ee (-(y * ((j : ℝ) / M - v)))
        = ∑ y ∈ range (M - n + 1), if x = y + i then (M : ℂ) * (c i * ee (-(v * i))) else 0 := by
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      simp only [Finset.mem_range] at hi hx hy
      have hk : |((x : ℤ) - y - i)| < M := by
        rw [abs_lt]; constructor <;> omega
      have e1 : ∀ j : ℕ, c i * ee (-((j : ℝ) / M * i)) * ee (x * ((j : ℝ) / M - v)) *
          ee (-(y * ((j : ℝ) / M - v)))
          = c i * ee (-(v * i)) * ee (((x : ℤ) - y - i : ℤ) * ((j : ℝ) / M - v)) := by
        intro j
        rw [mul_assoc, mul_assoc, mul_assoc, ← ee_add, ← ee_add, ← ee_add]
        congr 2; push_cast; ring
      simp_rw [e1, ← Finset.mul_sum, sum_ee_shift M hM0 v _ hk]
      by_cases hxy : x = y + i
      · rw [if_pos (by omega), if_pos hxy]; ring
      · rw [if_neg (by omega), if_neg hxy]; ring
    rw [Finset.sum_congr rfl inner, Finset.sum_comm]
    have inner2 : ∀ y ∈ range (M - n + 1), ∑ x ∈ range M,
        (if x = y + i then (M : ℂ) * (c i * ee (-(v * i))) else 0)
        = (M : ℂ) * (c i * ee (-(v * i))) := by
      intro y hy
      simp only [Finset.mem_range] at hi hy
      rw [Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega))]
    rw [Finset.sum_congr rfl inner2]
    simp; ring
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum]

/-- **Grid bound.** For `M ≥ n ≥ 1` there is a grid point `j/M` with
`|P(v)|² (M - n + 1) ≤ M |P(j/M)|²`. -/
lemma grid_bound (n M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (c : ℕ → ℂ) (v : ℝ) :
    ∃ j ∈ range M, ‖poly c n v‖ ^ 2 * ((M - n + 1 : ℕ) : ℝ) ≤
      M * ‖poly c n ((j : ℝ) / M)‖ ^ 2 := by
  have hM0 : 0 < M := by omega
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (range M)
    (fun j : ℕ => ‖poly c n ((j : ℝ) / M)‖) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨j0, hj0, ?_⟩
  set a : ℕ := M - n + 1 with ha
  set Q := ‖poly c n ((j0 : ℝ) / M)‖
  have hQ : 0 ≤ Q := norm_nonneg _
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  -- triangle inequality on the identity
  have h1 : (a : ℝ) * M * ‖poly c n v‖ ≤
      Q * ∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖ := by
    have := congrArg norm (interp_identity n M hn hM c v)
    rw [norm_mul, norm_mul] at this
    simp only [Complex.norm_natCast] at this
    rw [this, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have := hmax j hj
    calc ‖poly c n ((j : ℝ) / M)‖ * ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖
        ≤ Q * ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖ := by gcongr
      _ = Q * (‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) := by ring
  -- Cauchy–Schwarz and Parseval
  have h2 : (∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) ^ 2 ≤
      ((M : ℝ) * M) * ((M : ℝ) * a) := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (range M)
      (fun j : ℕ => ‖dir M ((j : ℝ) / M - v)‖) (fun j : ℕ => ‖dir a ((j : ℝ) / M - v)‖)
    rw [parseval_dir M M hM0 le_rfl v, parseval_dir M a hM0 (by omega) v] at cs
    exact cs
  have hS0 : 0 ≤ ∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP0 : 0 ≤ ‖poly c n v‖ := norm_nonneg _
  have h3 : ((a : ℝ) * M * ‖poly c n v‖) ^ 2 ≤ Q ^ 2 * (((M : ℝ) * M) * ((M : ℝ) * a)) := by
    calc ((a : ℝ) * M * ‖poly c n v‖) ^ 2
        ≤ (Q * ∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) ^ 2 := by
          gcongr
      _ = Q ^ 2 * (∑ j ∈ range M, ‖dir M ((j : ℝ) / M - v)‖ * ‖dir a ((j : ℝ) / M - v)‖) ^ 2 := by
          ring
      _ ≤ Q ^ 2 * (((M : ℝ) * M) * ((M : ℝ) * a)) := by gcongr
  -- divide by `a M² a`
  have h4 : ((a : ℝ) * M) ^ 2 * (‖poly c n v‖ ^ 2 * a) ≤ ((a : ℝ) * M) ^ 2 * (M * Q ^ 2) := by
    nlinarith
  have hpos : 0 < ((a : ℝ) * M) ^ 2 := by positivity
  exact le_of_mul_le_mul_left h4 hpos

end PeriodicMAB.Upper.GridAux

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace PeriodicMAB.Upper.GridAux

lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {c c' : ℝ≥0} (h : HasSubgaussianMGF X c P) (hc : c ≤ c') : HasSubgaussianMGF X c' P :=
  ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 (by
    have : (c : ℝ) ≤ c' := hc
    have ht : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith))⟩

/-- Hoeffding-type tail for a weighted sum of the noises. -/
lemma weighted_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hε : IsSubGaussianNoise P ε σ) (S : Finset ℕ) (a : ℕ → ℝ)
    (A : ℝ≥0) (hA : ∑ s ∈ S, a s ^ 2 ≤ A) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ s ∈ S, a s * ε s ω} ≤ Real.exp (-t ^ 2 / (2 * (A * σ ^ 2 : ℝ≥0))) := by
  have hind : iIndepFun (fun s ω => a s * ε s ω) P :=
    hε.indep.comp (fun s x => a s * x) (fun s => measurable_const.mul measurable_id)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind
    (fun s (_ : s ∈ S) => (hε.mgf s).const_mul (a s))
  have hle : ∑ s ∈ S, (⟨a s ^ 2, sq_nonneg (a s)⟩ * σ ^ 2 : ℝ≥0) ≤ A * σ ^ 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    have e : ∀ i ∈ S, ((⟨a i ^ 2, sq_nonneg (a i)⟩ * σ ^ 2 : ℝ≥0) : ℝ) = a i ^ 2 * (σ : ℝ) ^ 2 :=
      fun i _ => rfl
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, NNReal.coe_mul, NNReal.coe_pow]
    gcongr
  exact (hasSubgaussianMGF_mono hsum hle).measure_ge_le ht

/-- Two-sided version. -/
lemma weighted_tail_abs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hε : IsSubGaussianNoise P ε σ) (S : Finset ℕ) (a : ℕ → ℝ)
    (A : ℝ≥0) (hA : ∑ s ∈ S, a s ^ 2 ≤ A) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ |∑ s ∈ S, a s * ε s ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (A * σ ^ 2 : ℝ≥0)))) := by
  have h1 := weighted_tail P ε σ hε S a A hA t ht
  have h2 := weighted_tail P ε σ hε S (fun s => -a s) A (by simpa using hA) t ht
  have hsub : {ω | t ≤ |∑ s ∈ S, a s * ε s ω|} ⊆
      {ω | t ≤ ∑ s ∈ S, a s * ε s ω} ∪ {ω | t ≤ ∑ s ∈ S, (fun s => -a s) s * ε s ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with h | h
    · right; simp only [neg_mul, Finset.sum_neg_distrib]; linarith
    · left; exact h
  calc P {ω | t ≤ |∑ s ∈ S, a s * ε s ω|}
      ≤ P ({ω | t ≤ ∑ s ∈ S, a s * ε s ω} ∪ {ω | t ≤ ∑ s ∈ S, (fun s => -a s) s * ε s ω}) :=
        measure_mono hsub
    _ ≤ P {ω | t ≤ ∑ s ∈ S, a s * ε s ω} + P {ω | t ≤ ∑ s ∈ S, (fun s => -a s) s * ε s ω} :=
        measure_union_le _ _
    _ = ENNReal.ofReal (P.real {ω | t ≤ ∑ s ∈ S, a s * ε s ω}) +
          ENNReal.ofReal (P.real {ω | t ≤ ∑ s ∈ S, (fun s => -a s) s * ε s ω}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (A * σ ^ 2 : ℝ≥0)))) +
          ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * (A * σ ^ 2 : ℝ≥0)))) := by
        gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (A * σ ^ 2 : ℝ≥0)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Pointwise tail of a normalized complex-weighted noise sum: for `|w_s| ≤ 1`,
`P(δ ≤ |(1/n) ∑_{s∈S} ε_s w_s|) ≤ 4 exp(-n δ²/(4σ²))` with `n = |S|`. -/
lemma pointwise_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ) (S : Finset ℕ)
    (n : ℕ) (hn : S.card = n) (hn1 : 1 ≤ n) (w : ℕ → ℂ) (hw : ∀ s, ‖w s‖ ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) :
    P {ω | δ ≤ ‖(1 / (n : ℂ)) * ∑ s ∈ S, (ε s ω : ℂ) * w s‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(n * δ ^ 2 / (4 * (σ : ℝ) ^ 2)))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set t : ℝ := δ / Real.sqrt 2 with htdef
  have ht : 0 ≤ t := by positivity
  set A : ℝ≥0 := (n : ℝ≥0)⁻¹ with hAdef
  have hre : ∑ s ∈ S, ((w s).re / n) ^ 2 ≤ A := by
    have : ∀ s ∈ S, ((w s).re / n) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
      intro s _
      rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]
      have := Complex.abs_re_le_norm (w s)
      have h1 := hw s
      rw [sq_le_one_iff_abs_le_one]; linarith
    calc ∑ s ∈ S, ((w s).re / n) ^ 2 ≤ ∑ s ∈ S, 1 / (n : ℝ) ^ 2 := Finset.sum_le_sum this
      _ = (A : ℝ) := by simp [hAdef, hn]; field_simp
  have him : ∑ s ∈ S, ((w s).im / n) ^ 2 ≤ A := by
    have : ∀ s ∈ S, ((w s).im / n) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
      intro s _
      rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]
      have := Complex.abs_im_le_norm (w s)
      have h1 := hw s
      rw [sq_le_one_iff_abs_le_one]; linarith
    calc ∑ s ∈ S, ((w s).im / n) ^ 2 ≤ ∑ s ∈ S, 1 / (n : ℝ) ^ 2 := Finset.sum_le_sum this
      _ = (A : ℝ) := by simp [hAdef, hn]; field_simp
  have hR := weighted_tail_abs P ε σ hε S (fun s => (w s).re / n) A hre t ht
  have hI := weighted_tail_abs P ε σ hε S (fun s => (w s).im / n) A him t ht
  have hsub : {ω | δ ≤ ‖(1 / (n : ℂ)) * ∑ s ∈ S, (ε s ω : ℂ) * w s‖} ⊆
      {ω | t ≤ |∑ s ∈ S, (fun s => (w s).re / n) s * ε s ω|} ∪
        {ω | t ≤ |∑ s ∈ S, (fun s => (w s).im / n) s * ε s ω|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    set z : ℂ := (1 / (n : ℂ)) * ∑ s ∈ S, (ε s ω : ℂ) * w s
    have hzre : z.re = ∑ s ∈ S, (w s).re / n * ε s ω := by
      simp only [z, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simp [Finset.mul_sum, Complex.div_re, Complex.div_im]
      apply Finset.sum_congr rfl; intro s _; field_simp
    have hzim : z.im = ∑ s ∈ S, (w s).im / n * ε s ω := by
      simp only [z, Complex.mul_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      simp [Finset.mul_sum, Complex.div_re, Complex.div_im]
      apply Finset.sum_congr rfl; intro s _; field_simp
    rw [← hzre, ← hzim]
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre2 : z.re ^ 2 < t ^ 2 := by
      have := abs_nonneg z.re
      nlinarith [sq_abs z.re]
    have him2 : z.im ^ 2 < t ^ 2 := by
      have := abs_nonneg z.im
      nlinarith [sq_abs z.im]
    have ht2 : t ^ 2 = δ ^ 2 / 2 := by
      rw [htdef, div_pow, Real.sq_sqrt (by norm_num)]
    have : ‖z‖ ^ 2 < δ ^ 2 := by rw [hz2]; linarith
    have hzn := norm_nonneg z
    nlinarith
  have hexp : -t ^ 2 / (2 * (A * σ ^ 2 : ℝ≥0)) = -(n * δ ^ 2 / (4 * (σ : ℝ) ^ 2)) := by
    have ht2 : t ^ 2 = δ ^ 2 / 2 := by
      rw [htdef, div_pow, Real.sq_sqrt (by norm_num)]
    rw [ht2]; push_cast; simp [hAdef]
    have : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
    field_simp; ring
  rw [hexp] at hR hI
  calc P {ω | δ ≤ ‖(1 / (n : ℂ)) * ∑ s ∈ S, (ε s ω : ℂ) * w s‖}
      ≤ P ({ω | t ≤ |∑ s ∈ S, (fun s => (w s).re / n) s * ε s ω|} ∪
        {ω | t ≤ |∑ s ∈ S, (fun s => (w s).im / n) s * ε s ω|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(n * δ ^ 2 / (4 * (σ : ℝ) ^ 2)))) +
          ENNReal.ofReal (2 * Real.exp (-(n * δ ^ 2 / (4 * (σ : ℝ) ^ 2)))) := add_le_add hR hI
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end PeriodicMAB.Upper.GridAux

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace PeriodicMAB.Upper.GridAux

lemma block_eq_Ico (n k : ℕ) : block n k = Ico (n * k + 1) (n * k + 1 + n) := by
  unfold block; ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro h <;>
    constructor <;> nlinarith [h.1, h.2]

lemma cexpNeg_eq_ee (v : ℝ) (s : ℕ) : cexpNeg v s = ee (-(v * s)) := by
  unfold cexpNeg ee; congr 1; push_cast; ring

lemma norm_cexpNeg (v : ℝ) (s : ℕ) : ‖cexpNeg v s‖ = 1 := by
  rw [cexpNeg_eq_ee, norm_ee]

/-- `|ε̃_k(v)|` is the modulus of a one-sided trigonometric polynomial of degree `< n`. -/
lemma norm_epsTilde_eq {Ω : Type*} (ε : ℕ → Ω → ℝ) (n k : ℕ) (v : ℝ) (ω : Ω) :
    ‖epsTilde ε n k v ω‖ =
      ‖poly (fun i => (ε (n * k + 1 + i) ω : ℂ) / n) n v‖ := by
  unfold epsTilde poly
  rw [block_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have : ∀ i ∈ range n, (ε (n * k + 1 + i) ω : ℂ) * cexpNeg v (n * k + 1 + i) =
      ee (-(v * (n * k + 1 : ℕ))) * ((ε (n * k + 1 + i) ω : ℂ) * ee (-(v * i))) := by
    intro i _
    rw [cexpNeg_eq_ee, ← mul_assoc, mul_comm (ee _) (ε _ _ : ℂ), mul_assoc, ← ee_add]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (n : ℂ)),
    mul_assoc, norm_mul, norm_ee, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _; ring

/-- **Uniform noise tail via the grid.** For `M ≥ n ≥ 1`,
`P(∃ v, δ ≤ |ε̃_k(v)|) ≤ 4M exp(-n δ² (M-n+1)/(4σ² M))`. -/
lemma eps_sup_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ)
    (n k M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    P {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖} ≤
      ENNReal.ofReal (4 * M * Real.exp (-(n * δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) /
        (4 * (σ : ℝ) ^ 2 * M)))) := by
  have hM0 : 0 < M := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM0
  have hapos : (0 : ℝ) < ((M - n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - n + 1 by omega)
  set δ' : ℝ := Real.sqrt (δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) / M) with hδ'
  have hδ'pos : 0 < δ' := Real.sqrt_pos.2 (by positivity)
  have hδ'sq : δ' ^ 2 = δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) / M := Real.sq_sqrt (by positivity)
  have hsub : {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖} ⊆
      ⋃ j ∈ range M, {ω | δ' ≤ ‖epsTilde ε n k ((j : ℝ) / M) ω‖} := by
    intro ω hω
    obtain ⟨v, hv⟩ := hω
    obtain ⟨j, hj, hjb⟩ := grid_bound n M hn hM (fun i => (ε (n * k + 1 + i) ω : ℂ) / n) v
    rw [← norm_epsTilde_eq, ← norm_epsTilde_eq] at hjb
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨j, hj, ?_⟩
    have h1 : δ ^ 2 ≤ ‖epsTilde ε n k v ω‖ ^ 2 := by
      have := hδ.le; nlinarith
    have h2 : δ' ^ 2 ≤ ‖epsTilde ε n k ((j : ℝ) / M) ω‖ ^ 2 := by
      rw [hδ'sq, div_le_iff₀ hMpos]
      nlinarith
    exact (pow_le_pow_iff_left₀ hδ'pos.le (norm_nonneg _) two_ne_zero).1 h2
  have hcard : (block n k).card = n := by
    rw [block_eq_Ico, Nat.card_Ico]; omega
  have hpt : ∀ j ∈ range M, P {ω | δ' ≤ ‖epsTilde ε n k ((j : ℝ) / M) ω‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(n * δ' ^ 2 / (4 * (σ : ℝ) ^ 2)))) := by
    intro j _
    exact pointwise_tail P ε σ hσ hε (block n k) n hcard hn (fun s => cexpNeg ((j : ℝ) / M) s)
      (fun s => (norm_cexpNeg _ _).le) δ' hδ'pos
  calc P {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖}
      ≤ P (⋃ j ∈ range M, {ω | δ' ≤ ‖epsTilde ε n k ((j : ℝ) / M) ω‖}) := measure_mono hsub
    _ ≤ ∑ j ∈ range M, P {ω | δ' ≤ ‖epsTilde ε n k ((j : ℝ) / M) ω‖} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range M, ENNReal.ofReal (4 * Real.exp (-(n * δ' ^ 2 / (4 * (σ : ℝ) ^ 2)))) :=
        Finset.sum_le_sum hpt
    _ = ENNReal.ofReal (4 * M * Real.exp (-(n * δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) /
        (4 * (σ : ℝ) ^ 2 * M)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ'sq]
        rw [show (M : ENNReal) = ENNReal.ofReal M by simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ.ne'
        have e : -((n : ℝ) * (δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) / M) / (4 * (σ : ℝ) ^ 2)) =
            -(n * δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) / (4 * (σ : ℝ) ^ 2 * M)) := by
          field_simp
        rw [e]; ring

end PeriodicMAB.Upper.GridAux


open PeriodicMAB.Upper in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ)
    (n k M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    P {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖} ≤
      ENNReal.ofReal (4 * M * Real.exp (-(n * δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) /
        (4 * (σ : ℝ) ^ 2 * M)))) :=
  PeriodicMAB.Upper.GridAux.eps_sup_tail P ε σ hσ hε n k M hn hM δ hδ
