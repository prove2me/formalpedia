-- Prove2me | solution 1 for CumulativeSparseDensitySharp.cumulative_sparse_density_sharp
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T23:17:35.153657+00:00
-- url     : https://prove2.me/submissions/4cc74e47-9382-4086-8843-8a1e5e747528

import Definitions.hex_4c.hex_24.Def_T69P01SparseDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- DensityUpper

noncomputable section

namespace CumulativeSparseDensitySharp

/-- The pointwise density ceiling bounds the cumulative integer count by the
corresponding ceiling sum. -/
theorem cumulativeCount_le_ceilingSum (β : ℝ) (n : ℕ) (count : ℕ → ℕ)
    (hcount : DensityAdmissible β count) :
    CumulativeCount count n ≤ CeilingSum β n := by
  unfold CumulativeCount CeilingSum
  apply Finset.sum_le_sum
  intro m hm
  exact hcount m

/-- Any bound for the ceiling sum immediately gives the uniform count bound. -/
theorem uniformCountUpper_of_ceilingSumUpper (β C N : ℝ)
    (hC : 0 < C)
    (hupper : ∀ n : ℕ, N ≤ n → CeilingSum β n ≤ C * SharpScale β n) :
    ∃ C' N' : ℝ, 0 < C' ∧ ∀ n : ℕ, N' ≤ n → ∀ count : ℕ → ℕ,
      DensityAdmissible β count → LayerCapacity count →
        CumulativeCount count n ≤ C' * SharpScale β n := by
  refine ⟨C, N, hC, ?_⟩
  intro n hn count hcount _hcapacity
  exact (cumulativeCount_le_ceilingSum β n count hcount).trans (hupper n hn)

/-- A concave power lies above its tangent at the right endpoint. -/
theorem rpow_tangent_lower (β m n : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm : 0 ≤ m) (hmn : m < n) :
    n ^ β - m ^ β ≥ β * n ^ (β - 1) * (n - m) := by
  have hn : 0 < n := lt_of_le_of_lt hm hmn
  have hconc := Real.concaveOn_rpow (le_of_lt hβ0) hβ1.le
  have hderiv := Real.hasDerivAt_rpow_const (x := n) (p := β) (Or.inl hn.ne')
  have hs := hconc.le_slope_of_hasDerivAt
    (show m ∈ Set.Ici (0 : ℝ) from hm)
    (show n ∈ Set.Ici (0 : ℝ) from hn.le) hmn hderiv
  rw [slope_def_field] at hs
  have hden : 0 < n - m := sub_pos.mpr hmn
  have hmul := (le_div_iff₀ hden).mp hs
  nlinarith

/-- Each ceiling term is bounded by the endpoint term times its exponential
decay, with the tangent slope at the endpoint. -/
theorem ceiling_term_le_exp_tail (β : ℝ) (m n : ℕ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hn : 0 < n) (hmn : m ≤ n) :
    LevelCeiling β m ≤ LevelCeiling β n *
      Real.exp (-(β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m)) := by
  have hmcast : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hncast : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hmn' : m = n
  · subst m
    simp [LevelCeiling]
  · have hlt : (m : ℝ) < (n : ℝ) := lt_of_le_of_ne hmcast (by
      intro h
      exact hmn' (by exact_mod_cast h))
    have htan := rpow_tangent_lower β (m : ℝ) (n : ℝ) hβ0 hβ1
      (Nat.cast_nonneg m) hlt
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hscaled :
        β * Real.log 2 * (n : ℝ) ^ (β - 1) * ((n : ℝ) - m) ≤
          Real.log 2 * ((n : ℝ) ^ β - (m : ℝ) ^ β) := by
      have h := mul_le_mul_of_nonneg_left htan hlog.le
      nlinarith [h]
    have hexp :
        Real.exp (Real.log 2 * (m : ℝ) ^ β) ≤
          Real.exp (Real.log 2 * (n : ℝ) ^ β -
            (β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m)) :=
      Real.exp_le_exp.mpr (by nlinarith [hscaled])
    have hconvert (x : ℝ) : Real.rpow 2 x = Real.exp (Real.log 2 * x) :=
      Real.rpow_def_of_pos (show 0 < (2 : ℝ) by norm_num) x
    calc
      LevelCeiling β m = Real.exp (Real.log 2 * (m : ℝ) ^ β) := by
        change Real.rpow 2 ((m : ℝ) ^ β) = _
        exact hconvert _
      _ ≤ Real.exp (Real.log 2 * (n : ℝ) ^ β -
          (β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m)) := hexp
      _ = LevelCeiling β n *
          Real.exp (-(β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m)) := by
        rw [show (Real.log 2 * (n : ℝ) ^ β -
          (β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m)) =
          Real.log 2 * (n : ℝ) ^ β +
          (-(β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m)) by ring]
        rw [Real.exp_add]
        change _ = Real.rpow 2 ((n : ℝ) ^ β) *
          Real.exp (-(β * Real.log 2 * (n : ℝ) ^ (β - 1)) * ((n : ℝ) - m))
        rw [← hconvert]

/- A finite exponential tail with rate at most one is bounded by `2 / lam`. -/
theorem exp_geometric_sum_bound (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, Real.exp (-lam * (j : ℝ)) ≤ 2 / lam := by
  let q := Real.exp (-lam)
  have hqpos : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hExp : 1 + lam ≤ Real.exp lam := by
    simpa [add_comm] using Real.add_one_le_exp lam
  have hrec : 1 / Real.exp lam ≤ 1 / (1 + lam) :=
    one_div_le_one_div_of_le (by linarith) hExp
  have hfrac : lam / 2 ≤ 1 - 1 / (1 + lam) := by
    have hden : 0 < 1 + lam := by linarith
    have hsq : lam * lam ≤ lam := by
      nlinarith [mul_le_mul_of_nonneg_left hlam1 hlam.le]
    field_simp
    nlinarith [hsq]
  have hgap : lam / 2 ≤ 1 - q := by
    dsimp [q]
    rw [Real.exp_neg]
    have hrec' : (Real.exp lam)⁻¹ ≤ 1 / (1 + lam) := by
      simpa [one_div] using hrec
    linarith
  have hgeom' : ∑ j ∈ Finset.range k, q ^ j ≤ 2 / lam := by
    have hden : 0 < 1 - q := sub_pos.mpr hq1
    have hgeomsum : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hden).2
      rw [geom_sum_mul_neg]
      exact sub_le_self 1 (pow_nonneg hqpos.le k)
    have hrecip : (1 - q)⁻¹ ≤ 2 / lam := by
      have h := one_div_le_one_div_of_le (by linarith) hgap
      simpa [one_div, div_eq_mul_inv, mul_comm] using h
    exact hgeomsum.trans hrecip
  calc
    ∑ j ∈ Finset.range k, Real.exp (-lam * (j : ℝ))
        = ∑ j ∈ Finset.range k, q ^ j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
    _ ≤ 2 / lam := hgeom'

/- Sum all levels by reflecting the finite interval around its endpoint and
applying the exponential-tail estimate. -/
theorem ceilingSum_le_endpoint_geometric (β : ℝ) (n : ℕ) (lam : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hn : 0 < n)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hlameq : lam = β * Real.log 2 * (n : ℝ) ^ (β - 1)) :
    CeilingSum β n ≤ LevelCeiling β n * (2 / lam) := by
  unfold CeilingSum
  rw [← Finset.sum_range_reflect (fun m => LevelCeiling β m) (n + 1)]
  calc
    ∑ j ∈ Finset.range (n + 1), LevelCeiling β (n - j) ≤
        ∑ j ∈ Finset.range (n + 1),
          LevelCeiling β n * Real.exp (-lam * (j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := by
        have : j < n + 1 := Finset.mem_range.mp hj
        omega
      have hterm := ceiling_term_le_exp_tail β (n - j) n hβ0 hβ1 hn (Nat.sub_le _ _)
      rw [← hlameq] at hterm
      have hcast : (n : ℝ) - ((n - j : ℕ) : ℝ) = (j : ℝ) := by
        rw [Nat.cast_sub hjn]
        ring
      rw [hcast] at hterm
      exact hterm
    _ = LevelCeiling β n *
        (∑ j ∈ Finset.range (n + 1), Real.exp (-lam * (j : ℝ))) := by
          rw [Finset.mul_sum]
    _ ≤ LevelCeiling β n * (2 / lam) := by
      apply mul_le_mul_of_nonneg_left
        (exp_geometric_sum_bound lam hlam hlam1 (n + 1))
      exact (Real.rpow_pos_of_pos (by norm_num) _).le
/- The sharp scale upper bound holds from level one onward. -/
theorem ceilingSum_asymptotic_upper (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C N : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
      CeilingSum β n ≤ C * SharpScale β n := by
  let C := 2 / (β * Real.log 2)
  refine ⟨C, 1, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro n hn
    have hnNat : 1 ≤ n := by exact_mod_cast hn
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hnNat
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hnNat
    have hncast : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog1 : Real.log 2 < 1 := by
      apply (Real.log_lt_iff_lt_exp (by norm_num)).2
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      norm_num at h ⊢
      linarith
    have hcoef : β * Real.log 2 < 1 := by
      calc
        β * Real.log 2 < β * 1 := mul_lt_mul_of_pos_left hlog1 hβ0
        _ = β := by ring
        _ < 1 := hβ1
    have hpowle : (n : ℝ) ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    let lam := β * Real.log 2 * (n : ℝ) ^ (β - 1)
    have hlam : 0 < lam := by
      dsimp [lam]
      positivity
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]
      exact le_of_lt (by
        calc
          β * Real.log 2 * (n : ℝ) ^ (β - 1) ≤ β * Real.log 2 := by
            simpa using mul_le_mul_of_nonneg_left hpowle (mul_nonneg hβ0.le hlogpos.le)
          _ < 1 := hcoef)
    have hpowinv : (n : ℝ) ^ (β - 1) = ((n : ℝ) ^ (1 - β))⁻¹ := by
      rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hncast.le]
    have hscale : 2 / lam = C * (n : ℝ) ^ (1 - β) := by
      dsimp [lam, C]
      rw [hpowinv]
      field_simp
    have hsum := ceilingSum_le_endpoint_geometric β n lam hβ0 hβ1 hnpos
      hlam hlam1 rfl
    calc
      CeilingSum β n ≤ LevelCeiling β n * (2 / lam) := hsum
      _ = C * SharpScale β n := by
        rw [hscale, SharpScale]
        unfold LevelCeiling
        ring

/-- The first two clauses of the sharp cumulative-density statement: the
ceiling-series bound and its uniform consequence for admissible counts. -/
theorem sharpCumulativeDensity_upper_two (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ C N : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
      CeilingSum β n ≤ C * SharpScale β n) ∧
    (∃ C N : ℝ, 0 < C ∧ ∀ n : ℕ, N ≤ n → ∀ count : ℕ → ℕ,
      DensityAdmissible β count → LayerCapacity count →
        CumulativeCount count n ≤ C * SharpScale β n) := by
  obtain ⟨C, N, hC, hupper⟩ := ceilingSum_asymptotic_upper β hβ0 hβ1
  exact ⟨⟨C, N, hC, hupper⟩,
    uniformCountUpper_of_ceilingSumUpper β C N hC hupper⟩

end CumulativeSparseDensitySharp

-- DensityLower

noncomputable section

namespace CumulativeSparseDensitySharp
open Filter

/-- A layer count obtained by rounding down the ceiling and capping it by the
available number of binary strings. -/
def densityWitness (β : ℝ) (m : ℕ) : ℕ :=
  min ⌊LevelCeiling β m⌋₊ (2 ^ m)

theorem densityWitness_admissible (β : ℝ) : DensityAdmissible β (densityWitness β) := by
  intro m
  have hnonneg : 0 ≤ LevelCeiling β m := by
    simp only [LevelCeiling]
    exact Real.rpow_nonneg (by norm_num) _
  have hfloor : ((⌊LevelCeiling β m⌋₊ : ℕ) : ℝ) ≤ LevelCeiling β m :=
    Nat.floor_le hnonneg
  have hmin : ((min ⌊LevelCeiling β m⌋₊ (2 ^ m) : ℕ) : ℝ) ≤
      (⌊LevelCeiling β m⌋₊ : ℝ) := by
    exact_mod_cast (min_le_left ⌊LevelCeiling β m⌋₊ (2 ^ m))
  exact hmin.trans hfloor

theorem natFloor_ge_half_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith
theorem rpow_lower_by_ratio {β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    (x : ℝ) ^ β ≥ (x / y) * y ^ β := by
  let a : ℝ := x / y
  let b : ℝ := 1 - a
  have ha : 0 ≤ a := div_nonneg hx hy.le
  have hb : 0 ≤ b := by
    dsimp [b, a]
    rw [sub_nonneg]
    exact (div_le_one hy).2 hxy
  have hab : a + b = 1 := by dsimp [b]; ring
  have hconc := (Real.concaveOn_rpow hβ0.le hβ1).2 hy.le (le_rfl : 0 ≤ (0 : ℝ))
    ha hb hab
  have hpoint : a * y + b * 0 = x := by
    dsimp [a, b]
    field_simp [ne_of_gt hy]
    ring
  have hzero : (0 : ℝ) ^ β = 0 := Real.zero_rpow (ne_of_gt hβ0)
  calc
    x ^ β = (a * y + b * 0) ^ β := by rw [hpoint]
    _ ≥ a * y ^ β := by simpa [smul_eq_mul, hzero] using hconc
    _ = x / y * y ^ β := by simp [a]

theorem densityWitness_ge_half_of_cap_inactive (β : ℝ) (m : ℕ)
    (hlarge : 2 ≤ LevelCeiling β m)
    (hcap : ⌊LevelCeiling β m⌋₊ ≤ 2 ^ m) :
    LevelCeiling β m / 2 ≤ (densityWitness β m : ℝ) := by
  rw [densityWitness, min_eq_left hcap]
  exact natFloor_ge_half_of_two_le hlarge
theorem densityWitness_cap_inactive (β : ℝ) (hβ1 : β < 1) {m : ℕ}
    (hm : 1 ≤ m) : ⌊LevelCeiling β m⌋₊ ≤ 2 ^ m := by
  have hmReal : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hpower : (m : ℝ) ^ β ≤ (m : ℝ) := by
    calc
      (m : ℝ) ^ β ≤ (m : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hmReal hβ1.le
      _ = (m : ℝ) := Real.rpow_one _
  have hceiling : LevelCeiling β m ≤ (2 ^ m : ℝ) := by
    calc
      LevelCeiling β m = Real.rpow 2 ((m : ℝ) ^ β) := rfl
      _ ≤ Real.rpow 2 (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hpower
      _ = (2 ^ m : ℝ) := by exact Real.rpow_natCast 2 m
  have hnonneg : 0 ≤ LevelCeiling β m := by
    simp only [LevelCeiling]
    exact Real.rpow_nonneg (by norm_num) _
  have hfloor : ((⌊LevelCeiling β m⌋₊ : ℕ) : ℝ) ≤ (2 ^ m : ℝ) :=
    (Nat.floor_le hnonneg).trans hceiling
  exact_mod_cast hfloor
theorem rpow_window_lower {β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y)
    (hwidth : y - x ≤ y ^ (1 - β) / 2) :
    y ^ β ≤ x ^ β + 1 / 2 := by
  have hratio := rpow_lower_by_ratio hβ0 hβ1 hx hy hxy
  have hgap : (y - x) / y * y ^ β ≤ (1 : ℝ) / 2 := by
    calc
      (y - x) / y * y ^ β = (y - x) * y ^ (β - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one y]
        rw [mul_assoc, ← Real.rpow_add hy]
        congr 2
        ring
      _ ≤ (y ^ (1 - β) / 2) * y ^ (β - 1) :=
        mul_le_mul_of_nonneg_right hwidth (by positivity)
      _ = (1 : ℝ) / 2 := by
        calc
          (y ^ (1 - β) / 2) * y ^ (β - 1) =
              (y ^ (1 - β) * y ^ (β - 1)) / 2 := by ring
          _ = 1 / 2 := by
            rw [← Real.rpow_add hy]
            have hexp : (1 - β) + (β - 1) = 0 := by ring
            rw [hexp, Real.rpow_zero]
  have hsplit : x / y * y ^ β =
      y ^ β - ((y - x) / y * y ^ β) := by
    field_simp [ne_of_gt hy]
    ring
  rw [hsplit] at hratio
  linarith
theorem densityWitness_window_term_lower {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hwidth : (n : ℝ) - m ≤ (n : ℝ) ^ (1 - β) / 2)
    (hnlarge : 4 ≤ LevelCeiling β n) :
    LevelCeiling β n / 4 ≤ (densityWitness β m : ℝ) := by
  have hnpos : 0 < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hpower := rpow_window_lower hβ0 hβ1.le (by positivity : 0 ≤ (m : ℝ))
    hnpos (by exact_mod_cast hmn) hwidth
  have hmono : Real.rpow 2 ((n : ℝ) ^ β - 1) ≤ Real.rpow 2 ((m : ℝ) ^ β) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  have hhalf : LevelCeiling β n / 2 ≤ LevelCeiling β m := by
    rw [LevelCeiling, LevelCeiling]
    calc
      Real.rpow 2 ((n : ℝ) ^ β) / 2 =
          Real.rpow 2 ((n : ℝ) ^ β - 1) := by
            change (2 : ℝ) ^ ((n : ℝ) ^ β) / 2 =
              (2 : ℝ) ^ ((n : ℝ) ^ β - 1)
            rw [Real.rpow_sub (by norm_num)]
            norm_num
      _ ≤ Real.rpow 2 ((m : ℝ) ^ β) := hmono
  have hmlarge : 2 ≤ LevelCeiling β m := by linarith
  have hcap := densityWitness_cap_inactive β hβ1 hm
  have hfloor := densityWitness_ge_half_of_cap_inactive β m hmlarge hcap
  linarith





theorem cumulativeCount_ge_window (count : ℕ → ℕ) (n L : ℕ) (c : ℝ)
    (hL : L ≤ n)
    (hterm : ∀ i < L, c ≤ (count (n - L + 1 + i) : ℝ)) :
    (L : ℝ) * c ≤ CumulativeCount count n := by
  have hsplit : n + 1 = (n - L + 1) + L := by omega
  unfold CumulativeCount
  rw [hsplit, Finset.sum_range_add]
  have hfirst : 0 ≤ ∑ i ∈ Finset.range (n - L + 1), (count i : ℝ) := by
    apply Finset.sum_nonneg
    intro i hi
    exact Nat.cast_nonneg _
  have hlast : (L : ℝ) * c ≤
      ∑ i ∈ Finset.range L, (count (n - L + 1 + i) : ℝ) := by
    calc
      (L : ℝ) * c = ∑ _i ∈ Finset.range L, c := by simp
      _ ≤ ∑ i ∈ Finset.range L, (count (n - L + 1 + i) : ℝ) :=
        Finset.sum_le_sum fun i hi => hterm i (Finset.mem_range.mp hi)
  linarith

theorem densityWitness_cumulative_lower (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ c N : ℝ, 0 < c ∧ ∃ count : ℕ → ℕ,
      DensityAdmissible β count ∧ LayerCapacity count ∧
        ∀ n : ℕ, N ≤ n →
          c * SharpScale β n ≤ CumulativeCount count n := by
  have hscale_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ1)).comp tendsto_natCast_atTop_atTop
  have hexp_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have hceiling_tendsto : Tendsto (fun n : ℕ => LevelCeiling β n) atTop atTop := by
    change Tendsto (fun n : ℕ => Real.rpow 2 ((n : ℝ) ^ β)) atTop atTop
    exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hexp_tendsto
  have hevent : ∀ᶠ n : ℕ in atTop,
      4 ≤ (n : ℝ) ^ (1 - β) ∧ 4 ≤ LevelCeiling β n :=
    (tendsto_atTop.1 hscale_tendsto 4).and (tendsto_atTop.1 hceiling_tendsto 4)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨1 / 16, n₀, by norm_num, densityWitness β,
    densityWitness_admissible β, (by intro m; exact min_le_right _ _), ?_⟩
  intro n hn
  have hnNat : n₀ ≤ n := by exact_mod_cast hn
  have hnlarge := hn₀ n hnNat
  let scale : ℝ := (n : ℝ) ^ (1 - β)
  let L : ℕ := ⌊scale / 2⌋₊
  have hnreal : 1 ≤ (n : ℝ) := by
    have hnat : 1 ≤ n := by
      by_contra h
      have hzero : n = 0 := by omega
      subst n
      norm_num [LevelCeiling, Real.zero_rpow hβ0.ne'] at hnlarge
    exact_mod_cast hnat
  have hscale_le_n : scale / 2 ≤ (n : ℝ) := by
    have hpow : (n : ℝ) ^ (1 - β) ≤ (n : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (x := (n : ℝ)) (y := 1 - β) (z := 1)
          hnreal (by linarith))
    dsimp [scale]
    linarith
  have hLle : L ≤ n := by
    have hfloor : (L : ℝ) ≤ scale / 2 := by
      dsimp [L]
      exact Nat.floor_le (by positivity)
    exact_mod_cast hfloor.trans hscale_le_n
  have hLlower : scale / 4 ≤ (L : ℝ) := by
    have hhalf : 2 ≤ scale / 2 := by linarith [hnlarge.1]
    have hfloor := natFloor_ge_half_of_two_le hhalf
    have hfloor' : scale / 4 ≤ (⌊scale / 2⌋₊ : ℝ) := by
      linarith
    simpa [L] using hfloor'
  have hfloor_upper : (L : ℝ) ≤ scale / 2 := by
    dsimp [L]
    exact Nat.floor_le (by positivity)
  have hwindow : (L : ℝ) * (LevelCeiling β n / 4) ≤
      CumulativeCount (densityWitness β) n := by
    apply cumulativeCount_ge_window (densityWitness β) n L (LevelCeiling β n / 4) hLle
    intro i hi
    let m := n - L + 1 + i
    have hmpos : 1 ≤ m := by dsimp [m]; omega
    have hmn : m ≤ n := by dsimp [m]; omega
    have hdiffNat : n - m ≤ L := by dsimp [m]; omega
    have hdiff : (n : ℝ) - (m : ℝ) ≤ scale / 2 := by
      have hcast : (n : ℝ) - (m : ℝ) = ((n - m : ℕ) : ℝ) := by
        dsimp [m]
        rw [Nat.cast_sub (by omega : n - L + 1 + i ≤ n)]
      have hdiffL : ((n - m : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast hdiffNat
      rw [hcast]
      exact hdiffL.trans hfloor_upper
    have hterm := densityWitness_window_term_lower hβ0 hβ1 hmpos hmn hdiff hnlarge.2
    exact hterm
  have hprod : SharpScale β n / 16 ≤
      (L : ℝ) * (LevelCeiling β n / 4) := by
    have hceil_nonneg : 0 ≤ LevelCeiling β n := by
      simp only [LevelCeiling]
      exact Real.rpow_nonneg (by norm_num) _
    unfold SharpScale
    dsimp [scale]
    calc
      ((n : ℝ) ^ (1 - β) * LevelCeiling β n) / 16 =
          (scale / 4) * (LevelCeiling β n / 4) := by dsimp [scale]; ring
      _ ≤ (L : ℝ) * (LevelCeiling β n / 4) :=
        mul_le_mul_of_nonneg_right hLlower (by positivity)
  calc
    (1 / 16) * SharpScale β n = SharpScale β n / 16 := by ring
    _ ≤ (L : ℝ) * (LevelCeiling β n / 4) := hprod
    _ ≤ CumulativeCount (densityWitness β) n := hwindow

theorem densityWitness_capacity (β : ℝ) : LayerCapacity (densityWitness β) := by
  intro m
  exact min_le_right _ _

end CumulativeSparseDensitySharp

-- DensityFinal

namespace CumulativeSparseDensitySharp

theorem full_density_sharp (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    SharpCumulativeDensity β := by
  have hu := sharpCumulativeDensity_upper_two β hβ0 hβ1
  exact ⟨hu.1, hu.2, densityWitness_cumulative_lower β hβ0 hβ1⟩

end CumulativeSparseDensitySharp


theorem solution (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    CumulativeSparseDensitySharp.SharpCumulativeDensity β :=
  CumulativeSparseDensitySharp.full_density_sharp β hβ0 hβ1
