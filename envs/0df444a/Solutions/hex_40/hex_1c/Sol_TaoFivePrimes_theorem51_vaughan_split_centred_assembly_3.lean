-- Prove2me | solution 3 for TaoFivePrimes.theorem51_vaughan_split_centred_assembly
-- status  : ACCEPTED   (disprove)
-- author  : @go6602
-- created : 2026-12-04T01:48:40.154418+00:00
-- url     : https://prove2.me/submissions/85b91879-0c6d-432e-8da9-997bb139480e

import Definitions.hex_c8.hex_b7.Def_TaoFivePrimes_TypeIEnvelopeInterfaces
set_option autoImplicit false

section Part1
open Complex Real MeasureTheory Set Filter Topology
open scoped BigOperators

namespace DisproveT51Part1

/-- Real Dirichlet character mod 4: `1` for `n ≡ 1 [MOD 4]`, `-1` for `n ≡ 3 [MOD 4]`, `0` if even. -/
def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma sin_half_pi_nat (n : ℕ) : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) = chi4 n := by
  have h1 : 2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) * (Real.pi / 2) := by ring
  rw [h1]
  have hmod : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : (n : ℝ) * (Real.pi / 2) = (n % 4 : ℕ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    have : (n : ℝ) = 4 * (n / 4 : ℕ) + (n % 4 : ℕ) := by exact_mod_cast hmod
    rw [this]; ring
  rw [hr, Real.sin_add_nat_mul_two_pi]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  have h2 : n % 2 = (n % 4) % 2 := by omega
  unfold chi4
  rw [h2]
  interval_cases (n % 4)
  · simp
  · simp
  · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · simp [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]

lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

lemma oddKernel_quarter_sixteen (u : ℝ) (hu : 0 < u) :
    HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * u) =
      (1 / 8 : ℝ) * HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) u := by
  have h16 : 0 < 16 * u := by positivity
  have h_odd := (HurwitzZeta.hasSum_int_oddKernel (1 / 4 : ℝ) h16).nat_add_neg_add_one
  have h_sin := (HurwitzZeta.hasSum_nat_sinKernel (1 / 4 : ℝ) hu).mul_left (1 / 8 : ℝ)
  have h_sin4 : HasSum (fun k : ℕ =>
      ∑ j ∈ Finset.range 4,
        (1 / 8 : ℝ) * (2 * ((4 * k + j : ℕ) : ℝ) *
          Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + j : ℕ) : ℝ)) *
          Real.exp (-Real.pi * ((4 * k + j : ℕ) : ℝ) ^ 2 * u)))
      ((1 / 8 : ℝ) * HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) u) := by
    let e : ℕ × Fin 4 ≃ ℕ :=
      { toFun := fun p => 4 * p.1 + p.2.val
        invFun := fun n => (n / 4, ⟨n % 4, Nat.mod_lt n (by omega)⟩)
        left_inv := fun ⟨k, ⟨j, hj⟩⟩ => by ext <;> dsimp <;> omega
        right_inv := fun n => by dsimp; omega }
    have hcomp := (e.hasSum_iff).mpr h_sin
    have hprod := hcomp.prod_fiberwise (fun k => hasSum_fintype _)
    refine hprod.congr_fun fun k => ?_
    rw [Fin.sum_univ_four]
    simp [Finset.sum_range_succ, e]
  refine h_odd.unique (h_sin4.congr_fun fun k => ?_)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hs0 : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + 0 : ℕ) : ℝ)) = 0 := by
    rw [sin_half_pi_nat]; unfold chi4
    have h1 : (4 * k) % 2 = 0 := by omega
    simp [h1]
  have hs1 : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + 1 : ℕ) : ℝ)) = 1 := by
    rw [sin_half_pi_nat]; unfold chi4
    have h1 : (4 * k + 1) % 2 ≠ 0 := by omega
    have h2 : (4 * k + 1) % 4 = 1 := by omega
    simp [h1, h2]
  have hs2 : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + 2 : ℕ) : ℝ)) = 0 := by
    rw [sin_half_pi_nat]; unfold chi4
    have h1 : (4 * k + 2) % 2 = 0 := by omega
    simp [h1]
  have hs3 : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * ((4 * k + 3 : ℕ) : ℝ)) = -1 := by
    rw [sin_half_pi_nat]; unfold chi4
    have h1 : (4 * k + 3) % 2 ≠ 0 := by omega
    have h2 : (4 * k + 3) % 4 ≠ 1 := by omega
    simp [h1]
  rw [hs0, hs1, hs2, hs3]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg_one, Int.cast_natCast,
    Int.cast_neg, Int.cast_add, Int.cast_one]
  push_cast
  have he1 : -Real.pi * ((k : ℝ) + 1 / 4) ^ 2 * (16 * u) = -Real.pi * (4 * (k : ℝ) + 1) ^ 2 * u := by
    ring
  have he3 : -Real.pi * (-((k : ℝ) + 1) + 1 / 4) ^ 2 * (16 * u) = -Real.pi * (4 * (k : ℝ) + 3) ^ 2 * u := by
    ring
  rw [he1, he3]
  ring

lemma sinKernel_quarter_self_dual (v : ℝ) (hv : 0 < v) :
    HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (1 / (4 * v)) =
      v ^ (3 / 2 : ℝ) * HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) := by
  have hu : 0 < v / 4 := by positivity
  have h1 := oddKernel_quarter_sixteen (v / 4) hu
  have h2 := HurwitzZeta.oddKernel_functional_equation ((1 / 4 : ℝ) : UnitAddCircle) (16 * (v / 4))
  have h16 : 16 * (v / 4) = 4 * v := by ring
  rw [h16] at h1 h2
  rw [h1] at h2
  have hpow : (4 * v) ^ (3 / 2 : ℝ) = 8 * v ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hv.le]
    have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h4]
  rw [hpow] at h2
  have hpos : (8 * v ^ (3 / 2 : ℝ)) ≠ 0 := by positivity
  have h3 := congrArg (fun x => (8 * v ^ (3 / 2 : ℝ)) * x) h2
  field_simp [hpos] at h3 ⊢
  linarith

/-- Self-dual completed L-function on the critical line: `4^((s+1)/2) * completedSinZeta (1/4) s`. -/
noncomputable def LambdaReal (γ : ℝ) : ℝ :=
  ∫ v in Ioi (1 : ℝ),
    HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) *
      v ^ (-(1 / 4 : ℝ)) * Real.cos (γ / 2 * Real.log v)

private lemma cpow_of_pos_inv {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ (-w) = (a : ℂ) ^ w := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (inv_pos.mpr ha).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    ← Complex.ofReal_log (inv_pos.mpr ha).le, ← Complex.ofReal_log ha.le, Real.log_inv]
  push_cast
  ring_nf

private lemma conj_ofReal_cpow {v : ℝ} (hv : 0 < v) (z : ℂ) :
    starRingEnd ℂ ((v : ℂ) ^ z) = (v : ℂ) ^ (starRingEnd ℂ z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'),
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hv.le, Complex.conj_ofReal]

lemma completedSinZeta_quarter_critLine (γ : ℝ) :
    (4 : ℂ) ^ (((1 / 2 : ℂ) + (γ : ℂ) * I + 1) / 2) *
      HurwitzZeta.completedSinZeta ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 2 : ℂ) + (γ : ℂ) * I) =
    (LambdaReal γ : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
  set w : ℂ := (s + 1) / 2
  have hw_eq : w = (3 / 4 : ℂ) + (γ / 2 : ℂ) * I := by
    simp only [w, s]; ring
  rw [HurwitzZeta.completedSinZeta,
    (HurwitzZeta.isStrong_hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).symm_Λ_eq]
  change (4 : ℂ) ^ w * (mellin (fun t : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℂ)) w / 2) = _
  have hscale := mellin_comp_mul_left
    (fun t : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℂ)) w (a := (1 / 4 : ℝ)) (by norm_num)
  have h4w : ((1 / 4 : ℝ) : ℂ) ^ (-w) = (4 : ℂ) ^ w := by
    simpa [one_div] using cpow_of_pos_inv (a := (4 : ℝ)) (by norm_num) w
  rw [h4w] at hscale
  have hmul : (4 : ℂ) ^ w * (mellin (fun t : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℂ)) w / 2) =
      mellin (fun v : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ)) w / 2 := by
    have : (fun v : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 4 : ℝ) * v) : ℂ)) =
        (fun v : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ)) := by
      ext v; ring_nf
    rw [← this, hscale]; ring
  rw [hmul]
  have hconv : MellinConvergent (fun v : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ)) w := by
    have hmc := ((HurwitzZeta.isStrong_hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).symm.hasMellin w).1
    have hmc' := (MellinConvergent.comp_mul_left
      (f := fun t : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℂ))
      (s := w) (a := (1 / 4 : ℝ)) (by norm_num)).mpr hmc
    exact hmc'.congr (by filter_upwards with v; simp [div_eq_inv_mul])
  set K : ℝ → ℂ := fun v => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ)
  have hint0 : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (w - 1) • K v) (Ioi (0 : ℝ)) volume := hconv
  have hsplit : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] ((Ioo (0 : ℝ) 1 ∪ Ioi (1 : ℝ)) : Set ℝ) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := ({1} : Set ℝ)) ?_ (measure_singleton 1)
      intro x ⟨hx0, hxn⟩
      simp only [mem_union, mem_Ioo, mem_Ioi, not_or, not_and, not_lt] at hxn
      simp only [mem_singleton_iff]
      exact le_antisymm hxn.2 (hxn.1 hx0)
    · refine measure_mono_null (t := (∅ : Set ℝ)) ?_ measure_empty
      intro x ⟨hxu, hxn⟩
      exfalso; apply hxn
      rcases hxu with ⟨hx0, _⟩ | hx1
      · exact hx0
      · exact lt_trans zero_lt_one (mem_Ioi.mp hx1)
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioi (1 : ℝ)) :=
    disjoint_left.mpr fun x h1 h2 => not_lt_of_ge (le_of_lt (mem_Ioi.mp h2)) h1.2
  have hint_ioo : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (w - 1) • K v) (Ioo (0 : ℝ) 1) volume :=
    hint0.mono_set Ioo_subset_Ioi_self
  have hint_pos : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (w - 1) • K v) (Ioi (1 : ℝ)) volume :=
    hint0.mono_set (Ioi_subset_Ioi zero_le_one)
  have hml_split : mellin K w =
      (∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (w - 1) • K v) +
        (∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (w - 1) • K v) := by
    rw [mellin, setIntegral_congr_set hsplit,
      setIntegral_union hdisj measurableSet_Ioi hint_ioo hint_pos]
  change mellin K w / 2 = _
  rw [hml_split]
  have hsub : (∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (w - 1) • K v) =
      ∫ v in Ioi (1 : ℝ), (v : ℂ) ^ (1 / 2 - w) • K v := by
    have h1 : (∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (w - 1) • K v) =
        mellin ((Ioo (0 : ℝ) 1).indicator K) w := by
      rw [mellin]
      have hcongr : EqOn (fun v : ℝ => (v : ℂ) ^ (w - 1) • (Ioo (0 : ℝ) 1).indicator K v)
          ((Ioo (0 : ℝ) 1).indicator (fun v => (v : ℂ) ^ (w - 1) • K v)) (Ioi (0 : ℝ)) := by
        intro v _
        by_cases hv : v ∈ Ioo (0 : ℝ) 1 <;> simp [indicator, hv]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hci : mellin ((Ioo (0 : ℝ) 1).indicator K) w =
        mellin (fun v => (Ioo (0 : ℝ) 1).indicator K v⁻¹) (-w) := by
      simpa [neg_neg] using (mellin_comp_inv ((Ioo (0 : ℝ) 1).indicator K) (-w)).symm
    rw [h1, hci, mellin]
    have h2 : ∀ v ∈ Ioi (0 : ℝ),
        (v : ℂ) ^ (-w - 1) • (Ioo (0 : ℝ) 1).indicator K v⁻¹ =
        (Ioi (1 : ℝ)).indicator (fun v => (v : ℂ) ^ (1 / 2 - w) • K v) v := by
      intro v hv
      have hv0 : 0 < v := hv
      have hiff : v⁻¹ ∈ Ioo (0 : ℝ) 1 ↔ v ∈ Ioi (1 : ℝ) := by
        simp only [mem_Ioo, mem_Ioi, inv_pos, hv0, true_and]
        exact inv_lt_one_iff₀.trans (by simp [hv0.not_ge])
      by_cases hv1 : 1 < v
      · have hvinv : v⁻¹ ∈ Ioo (0 : ℝ) 1 := hiff.mpr hv1
        simp only [indicator_of_mem hvinv, indicator_of_mem (mem_Ioi.mpr hv1), smul_eq_mul, K]
        have hsd := sinKernel_quarter_self_dual v hv0
        have heq : v⁻¹ / 4 = 1 / (4 * v) := by ring
        rw [heq, hsd, Complex.ofReal_mul]
        have hpow : (v : ℂ) ^ (-w - 1) * ((v ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (v : ℂ) ^ (1 / 2 - w) := by
          rw [Complex.ofReal_cpow hv0.le, ← Complex.cpow_add _ _ (by exact_mod_cast hv0.ne')]
          congr 1; push_cast; ring
        rw [← mul_assoc, hpow]
      · have hvinv : v⁻¹ ∉ Ioo (0 : ℝ) 1 := mt hiff.mp hv1
        have hv1' : v ∉ Ioi (1 : ℝ) := hv1
        simp [indicator_of_notMem hvinv, indicator_of_notMem hv1']
    rw [setIntegral_congr_fun measurableSet_Ioi h2,
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  rw [hsub]
  have hconj_eq : ∀ v ∈ Ioi (1 : ℝ),
      (v : ℂ) ^ (1 / 2 - w) • K v = Complex.conjCLE ((v : ℂ) ^ (w - 1) • K v) := by
    intro v hv
    have hv0 : 0 < v := lt_trans zero_lt_one hv
    simp only [Complex.conjCLE_apply, smul_eq_mul, map_mul, K, Complex.conj_ofReal]
    rw [conj_ofReal_cpow hv0]
    congr 2
    rw [hw_eq]
    simp only [map_sub, map_add, map_div₀, map_mul, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hint_neg : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (1 / 2 - w) • K v) (Ioi (1 : ℝ)) volume := by
    have hconj_int : IntegrableOn (fun v : ℝ => Complex.conjCLE ((v : ℂ) ^ (w - 1) • K v)) (Ioi (1 : ℝ)) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_pos
    exact hconj_int.congr_fun (fun v hv => (hconj_eq v hv).symm) measurableSet_Ioi
  rw [← integral_add hint_neg hint_pos, ← integral_div]
  have hcomb : ∀ v ∈ Ioi (1 : ℝ),
      ((v : ℂ) ^ (1 / 2 - w) • K v + (v : ℂ) ^ (w - 1) • K v) / 2 =
      ((HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) *
        v ^ (-(1 / 4 : ℝ)) * Real.cos (γ / 2 * Real.log v) : ℝ) : ℂ) := by
    intro v hv
    have hv0 : 0 < v := lt_trans zero_lt_one hv
    have hw1 : w - 1 = ((-(1 / 4 : ℝ) : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ) * I := by
      rw [hw_eq]; push_cast; ring
    have hw2 : 1 / 2 - w = ((-(1 / 4 : ℝ) : ℝ) : ℂ) + ((-(γ / 2 : ℝ) : ℝ) : ℂ) * I := by
      rw [hw_eq]; push_cast; ring
    have hcp : ∀ b : ℝ, (v : ℂ) ^ (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (b : ℂ) * I) =
        ((v ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp ((b * Real.log v : ℝ) * I) := by
      intro b
      rw [Complex.cpow_add _ _ (by exact_mod_cast hv0.ne'), ← Complex.ofReal_cpow hv0.le]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv0.ne'), ← Complex.ofReal_log hv0.le]
      push_cast; ring_nf
    simp only [smul_eq_mul, K, hw1, hw2, hcp, Complex.ofReal_mul, Complex.ofReal_cos]
    rw [Complex.cos]
    have hneg2 : ((-(γ / 2 : ℝ) : ℝ) : ℂ) * (Real.log v : ℂ) * I = -(((γ / 2 : ℝ) : ℂ) * (Real.log v : ℂ) * I) := by
      push_cast; ring
    rw [hneg2]
    simp only [neg_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcomb]
  simpa [LambdaReal] using (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (1 : ℝ)))
    (f := fun v : ℝ => HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) *
      v ^ (-(1 / 4 : ℝ)) * Real.cos (γ / 2 * Real.log v)))

lemma continuous_LambdaReal : Continuous LambdaReal := by
  have hre : LambdaReal = fun γ : ℝ =>
      ((4 : ℂ) ^ (((1 / 2 : ℂ) + (γ : ℂ) * I + 1) / 2) *
        HurwitzZeta.completedSinZeta ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 2 : ℂ) + (γ : ℂ) * I)).re := by
    ext γ
    rw [completedSinZeta_quarter_critLine γ, Complex.ofReal_re]
  rw [hre]
  have harg : Continuous (fun γ : ℝ => (1 / 2 : ℂ) + (γ : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hpow : Continuous (fun γ : ℝ => (4 : ℂ) ^ (((1 / 2 : ℂ) + (γ : ℂ) * I + 1) / 2)) := by
    have : (fun γ : ℝ => (4 : ℂ) ^ (((1 / 2 : ℂ) + (γ : ℂ) * I + 1) / 2)) =
        fun γ : ℝ => Complex.exp (Complex.log (4 : ℂ) * (((1 / 2 : ℂ) + (γ : ℂ) * I + 1) / 2)) := by
      ext γ; exact Complex.cpow_def_of_ne_zero (by norm_num) _
    rw [this]
    exact Complex.continuous_exp.comp (continuous_const.mul ((harg.add continuous_const).div_const 2))
  have hzeta : Continuous (fun γ : ℝ =>
      HurwitzZeta.completedSinZeta ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 2 : ℂ) + (γ : ℂ) * I)) :=
    (HurwitzZeta.differentiable_completedSinZeta _).continuous.comp harg
  exact Complex.continuous_re.comp (hpow.mul hzeta)

/-! ### Remainder bound for `sinKernel (1/4) (v/4)` on `[1, ∞)` -/

private lemma exp_three_ge_ten : (10 : ℝ) ≤ Real.exp 3 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h3 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3 ⊢
  linarith

private lemma exp_six_gt_seven : (7 : ℝ) < Real.exp 6 := by
  have h3 := exp_three_ge_ten
  have h6 : (10 : ℝ) ^ 2 ≤ (Real.exp 3) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
  rw [← Real.exp_nat_mul] at h6
  norm_num at h6 ⊢
  linarith

private lemma exp_seven_gt_thousand : (1000 : ℝ) < Real.exp 7 := by
  have h1 : (2.71 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h7 : (2.71 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
  rw [← Real.exp_nat_mul] at h7
  norm_num at h7 ⊢
  linarith

lemma sinKernel_quarter_rem_bound {v : ℝ} (hv : 1 ≤ v) :
    |HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) -
      2 * Real.exp (-Real.pi * v / 4)| ≤ 7 * Real.exp (-9 * Real.pi * v / 4) := by
  have hv0 : 0 < v / 4 := by linarith
  have hsum := HurwitzZeta.hasSum_nat_sinKernel (1 / 4 : ℝ) hv0
  let f : ℕ → ℝ := fun n =>
    2 * (n : ℝ) * Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) * Real.exp (-Real.pi * (n : ℝ) ^ 2 * (v / 4))
  have hf_sum : HasSum f (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4)) := hsum
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 2 * Real.exp (-Real.pi * v / 4) := by
    simp only [f, Nat.cast_one, mul_one, sin_half_pi_nat, one_pow]
    have hc1 : chi4 1 = 1 := by unfold chi4; simp
    rw [hc1]; ring_nf
  have hf2 : f 2 = 0 := by
    simp only [f, sin_half_pi_nat]
    have hc2 : chi4 2 = 0 := by unfold chi4; simp
    rw [hc2]; ring
  have hshift : HasSum (fun k : ℕ => f (k + 3))
      (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) - 2 * Real.exp (-Real.pi * v / 4)) := by
    have h3 := (hasSum_nat_add_iff' 3).mpr hf_sum
    have hfin : ∑ i ∈ Finset.range 3, f i = 2 * Real.exp (-Real.pi * v / 4) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, hf0, hf1, hf2]; ring
    rwa [hfin] at h3
  let g : ℕ → ℝ := fun k => 6 * Real.exp (-9 * Real.pi * v / 4) * (1 / 10 : ℝ) ^ k
  have hg_sum : HasSum g (6 * Real.exp (-9 * Real.pi * v / 4) * (1 - 1 / 10 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ k : ℕ, |f (k + 3)| ≤ g k := by
    intro k
    simp only [f, g, sin_half_pi_nat]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hchi : |chi4 (k + 3)| ≤ 1 := abs_chi4_le_one _
    have h1 : 2 * ((k + 3 : ℕ) : ℝ) * |chi4 (k + 3)| ≤ 2 * ((k + 3 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (by positivity) hchi
    have hlin : 2 * ((k + 3 : ℕ) : ℝ) ≤ 6 * Real.exp (k : ℝ) := by
      have hk : (k : ℝ) + 1 ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
      push_cast
      linarith
    have hexp : Real.exp (-Real.pi * ((k + 3 : ℕ) : ℝ) ^ 2 * (v / 4)) ≤
        Real.exp (-9 * Real.pi * v / 4) * Real.exp (-4 * (k : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpiv : (3 : ℝ) ≤ Real.pi * v := by nlinarith [Real.pi_gt_three]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (Real.pi * v) := by positivity
      have hexp_eq : -Real.pi * ((k + 3 : ℕ) : ℝ) ^ 2 * (v / 4) =
          -9 * Real.pi * v / 4 - (6 * (k : ℝ) + (k : ℝ) ^ 2) * (Real.pi * v) / 4 := by
        push_cast; ring
      rw [hexp_eq]
      nlinarith
    have hpow : Real.exp (k : ℝ) * Real.exp (-4 * (k : ℝ)) ≤ (1 / 10 : ℝ) ^ k := by
      rw [← Real.exp_add, show (k : ℝ) + -4 * (k : ℝ) = (k : ℝ) * (-3 : ℝ) by ring,
        Real.exp_nat_mul, Real.exp_neg]
      apply pow_le_pow_left₀ (by positivity)
      rw [one_div, inv_le_inv₀ (Real.exp_pos 3) (by norm_num)]
      exact exp_three_ge_ten
    calc 2 * ((k + 3 : ℕ) : ℝ) * |chi4 (k + 3)| * Real.exp (-Real.pi * ((k + 3 : ℕ) : ℝ) ^ 2 * (v / 4))
        ≤ 2 * ((k + 3 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 3 : ℕ) : ℝ) ^ 2 * (v / 4)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ (6 * Real.exp (k : ℝ)) * (Real.exp (-9 * Real.pi * v / 4) * Real.exp (-4 * (k : ℝ))) :=
          mul_le_mul hlin hexp (Real.exp_pos _).le (by positivity)
      _ = 6 * Real.exp (-9 * Real.pi * v / 4) * (Real.exp (k : ℝ) * Real.exp (-4 * (k : ℝ))) := by ring
      _ ≤ 6 * Real.exp (-9 * Real.pi * v / 4) * (1 / 10 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hnorm_sum : Summable (fun k => |f (k + 3)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hg_sum.summable
  have habs_le : |HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) -
      2 * Real.exp (-Real.pi * v / 4)| ≤ ∑' k, |f (k + 3)| := by
    rw [← hshift.tsum_eq]
    have hns : Summable (fun k => ‖f (k + 3)‖) := by
      simpa only [Real.norm_eq_abs] using hnorm_sum
    have hle := norm_tsum_le_tsum_norm hns
    simpa only [Real.norm_eq_abs] using hle
  have htsum_le : ∑' k, |f (k + 3)| ≤ 6 * Real.exp (-9 * Real.pi * v / 4) * (1 - 1 / 10 : ℝ)⁻¹ := by
    rw [← hg_sum.tsum_eq]
    exact hnorm_sum.tsum_le_tsum hterm hg_sum.summable
  have hnum : (6 : ℝ) * (1 - 1 / 10 : ℝ)⁻¹ ≤ 7 := by norm_num
  have hcoeff : 6 * Real.exp (-9 * Real.pi * v / 4) * (1 - 1 / 10 : ℝ)⁻¹ ≤
      7 * Real.exp (-9 * Real.pi * v / 4) := by
    have he : 0 ≤ Real.exp (-9 * Real.pi * v / 4) := (Real.exp_pos _).le
    calc 6 * Real.exp (-9 * Real.pi * v / 4) * (1 - 1 / 10 : ℝ)⁻¹
        = (6 * (1 - 1 / 10 : ℝ)⁻¹) * Real.exp (-9 * Real.pi * v / 4) := by ring
      _ ≤ 7 * Real.exp (-9 * Real.pi * v / 4) := mul_le_mul_of_nonneg_right hnum he
  exact le_trans (le_trans habs_le htsum_le) hcoeff

lemma sinKernel_quarter_ge_exp {v : ℝ} (hv : 1 ≤ v) :
    Real.exp (-Real.pi * v / 4) ≤ HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) := by
  have hrem := (abs_sub_le_iff.mp (sinKernel_quarter_rem_bound hv)).2
  have h7 : 7 * Real.exp (-9 * Real.pi * v / 4) ≤ Real.exp (-Real.pi * v / 4) := by
    have hsplit : Real.exp (-9 * Real.pi * v / 4) = Real.exp (-Real.pi * v / 4) * Real.exp (-(2 * Real.pi * v)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi * v := by nlinarith [Real.pi_gt_three]
    have hexp : 7 * Real.exp (-(2 * Real.pi * v)) ≤ 1 := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp (2 * Real.pi * v) := Real.exp_pos _
      rw [mul_inv_le_iff₀ hpos, one_mul]
      exact le_trans exp_six_gt_seven.le (Real.exp_le_exp.mpr h2pi)
    nlinarith [Real.exp_pos (-Real.pi * v / 4)]
  linarith

lemma integrableOn_sinKernel_quarter_Ioi (γ : ℝ) :
    IntegrableOn (fun v : ℝ =>
      HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) *
        v ^ (-(1 / 4 : ℝ)) * Real.cos (γ / 2 * Real.log v)) (Ioi (1 : ℝ)) volume := by
  have hmc := ((HurwitzZeta.isStrong_hurwitzOddFEPair ((1 / 4 : ℝ) : UnitAddCircle)).symm.hasMellin
    ((3 / 4 : ℂ) + (γ / 2 : ℂ) * I)).1
  have hmc' := (MellinConvergent.comp_mul_left
    (f := fun t : ℝ => (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℂ))
    (s := (3 / 4 : ℂ) + (γ / 2 : ℂ) * I) (a := (1 / 4 : ℝ)) (by norm_num)).mpr hmc
  have hint_full : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (((3 / 4 : ℂ) + (γ / 2 : ℂ) * I) - 1) •
      (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ)) (Ioi (0 : ℝ)) volume :=
    hmc'.congr (by filter_upwards with v; simp [div_eq_inv_mul])
  have hint0 : IntegrableOn (fun v : ℝ => (v : ℂ) ^ (((3 / 4 : ℂ) + (γ / 2 : ℂ) * I) - 1) •
      (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ)) (Ioi (1 : ℝ)) volume :=
    hint_full.mono_set (Ioi_subset_Ioi zero_le_one)
  have hre : IntegrableOn (fun v : ℝ => Complex.reCLM ((v : ℂ) ^ (((3 / 4 : ℂ) + (γ / 2 : ℂ) * I) - 1) •
      (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) : ℂ))) (Ioi (1 : ℝ)) volume :=
    Complex.reCLM.integrable_comp hint0
  refine hre.congr_fun (fun v hv => ?_) measurableSet_Ioi
  have hv0 : 0 < v := lt_trans zero_lt_one hv
  simp only [Complex.reCLM_apply, smul_eq_mul]
  have hw : ((3 / 4 : ℂ) + (γ / 2 : ℂ) * I) - 1 = ((-(1 / 4 : ℝ) : ℝ) : ℂ) + ((γ / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hw, Complex.cpow_add _ _ (by exact_mod_cast hv0.ne'), ← Complex.ofReal_cpow hv0.le,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hv0.ne'), ← Complex.ofReal_log hv0.le]
  have harg : (Real.log v : ℂ) * ((γ / 2 : ℝ) * I) = ((γ / 2 * Real.log v : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero, zero_mul]
  ring

lemma LambdaReal_zero_pos : 0 < LambdaReal 0 := by
  unfold LambdaReal
  simp only [zero_div, zero_mul, Real.cos_zero, mul_one]
  have hint : IntegrableOn (fun v : ℝ =>
      HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) * v ^ (-(1 / 4 : ℝ))) (Ioi (1 : ℝ)) volume := by
    simpa [zero_div, zero_mul, Real.cos_zero, mul_one] using integrableOn_sinKernel_quarter_Ioi 0
  have hlow_int : IntegrableOn (fun v : ℝ => Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ))) (Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (-(Real.pi / 4) * v)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(Real.pi / 4) < 0) 1)
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro v hv
      have hv0 : 0 < v := lt_trans zero_lt_one hv
      exact ((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
        (continuousAt_id.rpow_const (Or.inl hv0.ne'))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      have hv0 : 0 < v := lt_trans zero_lt_one hv
      have hvpow : v ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv1 (by norm_num)
      rw [Real.norm_of_nonneg (by positivity)]
      have heq : -Real.pi * v / 4 = -(Real.pi / 4) * v := by ring
      rw [heq]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hvpow
  have hge : ∫ v in Ioi (1 : ℝ), Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) ≤
      ∫ v in Ioi (1 : ℝ), HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) * v ^ (-(1 / 4 : ℝ)) := by
    refine setIntegral_mono_on hlow_int hint measurableSet_Ioi fun v hv => ?_
    have hv0 : 0 < v := lt_trans zero_lt_one hv
    exact mul_le_mul_of_nonneg_right (sinKernel_quarter_ge_exp (le_of_lt hv)) (by positivity)
  have hpos : 0 < ∫ v in Ioi (1 : ℝ), Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (1 : ℝ) ⊆ Function.support (fun v : ℝ => Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ))) ∩ Ioi (1 : ℝ) := by
        intro v hv
        refine ⟨?_, hv⟩
        simp only [Function.mem_support, ne_eq]
        have hv0 : 0 < v := lt_trans zero_lt_one hv
        positivity
      exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := lt_trans zero_lt_one hv
      positivity
    · exact hlow_int
  linarith

/-! ### Certified negativity of `LambdaReal 7` -/

/-- Transformed kernel `h(u) = exp(3/4 * u - π/4 * exp(u))` for `v = exp(u)`. -/
noncomputable def hKern (u : ℝ) : ℝ :=
  Real.exp ((3 / 4 : ℝ) * u - (Real.pi / 4) * Real.exp u)

lemma hKern_antitoneOn : AntitoneOn hKern (Ici (0 : ℝ)) := by
  intro u hu v hv huv
  apply Real.exp_le_exp.mpr
  have heu : 1 ≤ Real.exp u := Real.one_le_exp hu
  have hdiff : v - u ≤ Real.exp (v - u) - 1 := by linarith [Real.add_one_le_exp (v - u)]
  have hexp_diff : Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hstep : v - u ≤ Real.exp v - Real.exp u := by
    rw [hexp_diff]
    nlinarith [sub_nonneg.mpr huv]
  nlinarith

lemma hKern_pos (u : ℝ) : 0 < hKern u := Real.exp_pos _

lemma integrableOn_hKern_cos (a : ℝ) :
    IntegrableOn (fun u : ℝ => hKern u * Real.cos ((7 / 2 : ℝ) * u)) (Ioi a) volume := by
  have hint_exp : IntegrableOn (fun v : ℝ => Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v))
      (Ioi (Real.exp a)) volume := by
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (-(Real.pi / 4) * v) * (Real.exp a) ^ (-(1 / 4 : ℝ))) (Ioi (Real.exp a)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(Real.pi / 4) < 0) (Real.exp a)).mul_const _
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro v hv
      have hv0 : 0 < v := lt_trans (Real.exp_pos a) hv
      refine (((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
        ((continuousAt_id.rpow_const (Or.inl hv0.ne')))).mul
        (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log hv0.ne')))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hva : Real.exp a ≤ v := le_of_lt hv
      have hv0 : 0 < v := lt_trans (Real.exp_pos a) hv
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
      have h1 : |Real.cos ((7 / 2 : ℝ) * Real.log v)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : v ^ (-(1 / 4 : ℝ)) ≤ (Real.exp a) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos a) hva (by norm_num)
      have heq : -Real.pi * v / 4 = -(Real.pi / 4) * v := by ring
      rw [heq]
      calc Real.exp (-(Real.pi / 4) * v) * v ^ (-(1 / 4 : ℝ)) * |Real.cos ((7 / 2 : ℝ) * Real.log v)|
          ≤ Real.exp (-(Real.pi / 4) * v) * v ^ (-(1 / 4 : ℝ)) :=
            mul_le_of_le_one_right (by positivity) h1
        _ ≤ Real.exp (-(Real.pi / 4) * v) * (Real.exp a) ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hcomp := (integrableOn_comp_exp_Ioi (fun v : ℝ =>
      Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v)) a).mpr hint_exp
  refine hcomp.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Real.log_exp, hKern]
  rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← mul_assoc, ← mul_assoc,
    mul_comm (Real.exp u), mul_assoc (Real.exp (-Real.pi * Real.exp u / 4)),
    ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

lemma hKern_tail_nonpos :
    ∫ u in Ioi (5 * Real.pi / 7), hKern u * Real.cos ((7 / 2 : ℝ) * u) ≤ 0 := by
  set a0 : ℝ := 5 * Real.pi / 7
  set P : ℝ := 4 * Real.pi / 7
  have hP_pos : 0 < P := by positivity
  have hperiod : ∀ m : ℕ, ∫ u in (a0 + (m : ℝ) * P)..(a0 + ((m + 1 : ℕ) : ℝ) * P),
      hKern u * Real.cos ((7 / 2 : ℝ) * u) ≤ 0 := by
    intro m
    set am : ℝ := a0 + (m : ℝ) * P
    have hcont : Continuous (fun u : ℝ => hKern u * Real.cos ((7 / 2 : ℝ) * u)) :=
      (Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_cos.comp (by fun_prop))
    have hend : a0 + ((m + 1 : ℕ) : ℝ) * P = am + P := by push_cast; ring
    have hmid : am + P = (am + P / 2) + P / 2 := by ring
    rw [hend, ← intervalIntegral.integral_add_adjacent_intervals
      (b := am + P / 2) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h1 : (∫ u in am..(am + P / 2), hKern u * Real.cos ((7 / 2 : ℝ) * u)) =
        ∫ t in (0 : ℝ)..(P / 2), hKern (am + t) * Real.cos ((7 / 2 : ℝ) * (am + t)) := by
      simpa [add_zero] using (intervalIntegral.integral_comp_add_left
        (fun u => hKern u * Real.cos ((7 / 2 : ℝ) * u)) am (a := 0) (b := P / 2)).symm
    have h2 : (∫ u in (am + P / 2)..(am + P), hKern u * Real.cos ((7 / 2 : ℝ) * u)) =
        ∫ t in (0 : ℝ)..(P / 2), -(hKern (am + P / 2 + t) * Real.cos ((7 / 2 : ℝ) * (am + t))) := by
      have hshift : (∫ u in (am + P / 2)..(am + P), hKern u * Real.cos ((7 / 2 : ℝ) * u)) =
          ∫ t in (0 : ℝ)..(P / 2), hKern (am + P / 2 + t) * Real.cos ((7 / 2 : ℝ) * (am + P / 2 + t)) := by
        simpa [add_zero, hmid] using (intervalIntegral.integral_comp_add_left
          (fun u => hKern u * Real.cos ((7 / 2 : ℝ) * u)) (am + P / 2) (a := 0) (b := P / 2)).symm
      rw [hshift]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hpi : (7 / 2 : ℝ) * (am + P / 2 + t) = (7 / 2 : ℝ) * (am + t) + Real.pi := by
        simp only [P]; ring
      rw [hpi, Real.cos_add_pi]; ring
    have hi1 : IntervalIntegrable (fun t : ℝ => hKern (am + t) * Real.cos ((7 / 2 : ℝ) * (am + t))) volume 0 (P / 2) :=
      ((Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => -(hKern (am + P / 2 + t) * Real.cos ((7 / 2 : ℝ) * (am + t)))) volume 0 (P / 2) :=
      (((Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_cos.comp (by fun_prop))).neg).intervalIntegrable _ _
    rw [h1, h2, ← intervalIntegral.integral_add hi1 hi2]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(P / 2),
        -(hKern (am + t) * Real.cos ((7 / 2 : ℝ) * (am + t)) +
          -(hKern (am + P / 2 + t) * Real.cos ((7 / 2 : ℝ) * (am + t)))) := by
      refine intervalIntegral.integral_nonneg (by positivity : (0 : ℝ) ≤ P / 2) fun t ht => ?_
      have hcos_nonpos : Real.cos ((7 / 2 : ℝ) * (am + t)) ≤ 0 := by
        have harg : (7 / 2 : ℝ) * (am + t) = ((7 / 2 : ℝ) * t + Real.pi / 2) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          simp only [am, a0, P]; push_cast; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi_div_two]
        have h7t1 : 0 ≤ (7 / 2 : ℝ) * t := by linarith [ht.1]
        have h7t2 : (7 / 2 : ℝ) * t ≤ Real.pi := by
          have := ht.2
          simp only [P] at this
          linarith
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi h7t1 h7t2]
      have hanti : hKern (am + P / 2 + t) ≤ hKern (am + t) :=
        hKern_antitoneOn (mem_Ici.mpr (by linarith [ht.1, show 0 ≤ am by positivity]))
          (mem_Ici.mpr (by linarith [ht.1, show 0 ≤ am by positivity])) (by linarith)
      nlinarith
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  have hsum : ∀ n : ℕ, ∫ u in a0..(a0 + (n : ℝ) * P), hKern u * Real.cos ((7 / 2 : ℝ) * u) ≤ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcont : Continuous (fun u : ℝ => hKern u * Real.cos ((7 / 2 : ℝ) * u)) :=
        (Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_cos.comp (by fun_prop))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := a0 + (n : ℝ) * P) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      linarith [hperiod n]
  have htend : Tendsto (fun n : ℕ => ∫ u in a0..(a0 + (n : ℝ) * P), hKern u * Real.cos ((7 / 2 : ℝ) * u))
      atTop (nhds (∫ u in Ioi a0, hKern u * Real.cos ((7 / 2 : ℝ) * u))) := by
    have htop : Tendsto (fun n : ℕ => a0 + (n : ℝ) * P) atTop atTop :=
      tendsto_atTop_add_const_left _ a0 ((tendsto_natCast_atTop_atTop).atTop_mul_const hP_pos)
    exact intervalIntegral_tendsto_integral_Ioi a0 (integrableOn_hKern_cos a0) htop
  exact le_of_tendsto htend (Eventually.of_forall hsum)

/-! ### Elementary Taylor bounds for `sin`, `cos`, and `exp` -/

private lemma cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      have hp2 := (hasDerivAt_pow 2 t).div_const 2
      have hp4 := (hasDerivAt_pow 4 t).div_const 24
      refine (((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine (h1.sub (Real.hasDerivAt_cos t)).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [Real.sin_ge_sub_cube (interior_subset ht)])
  have hgx : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [g] at hgx
  norm_num at hgx
  linarith

private lemma sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
      have hp3 := (hasDerivAt_pow 3 t).div_const 6
      have hp5 := (hasDerivAt_pow 5 t).div_const 120
      refine (((hasDerivAt_id t).sub hp3).add hp5).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    exact h1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [cos_le_poly4 (interior_subset ht)])
  have hgx : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [g] at hgx
  norm_num at hgx
  linarith

private lemma poly6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
        (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
      have hp2 := (hasDerivAt_pow 2 t).div_const 2
      have hp4 := (hasDerivAt_pow 4 t).div_const 24
      have hp6 := (hasDerivAt_pow 6 t).div_const 720
      refine ((((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).sub hp6).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine ((Real.hasDerivAt_cos t).sub h1).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [sin_le_poly5 (interior_subset ht)])
  have hgx : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [g] at hgx
  norm_num at hgx
  linarith

private lemma poly7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) t := by
      have hp3 := (hasDerivAt_pow 3 t).div_const 6
      have hp5 := (hasDerivAt_pow 5 t).div_const 120
      have hp7 := (hasDerivAt_pow 7 t).div_const 5040
      refine ((((hasDerivAt_id t).sub hp3).add hp5).sub hp7).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    exact (Real.hasDerivAt_sin t).sub h1
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [poly6_le_cos (interior_subset ht)])
  have hgx : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [g] at hgx
  norm_num at hgx
  linarith

/-! ### Pure `ℤ` fixed-point interval arithmetic (`S = 100000`) for `N = 8` (40 slices) -/

private abbrev SZ : ℤ := 100000
private abbrev SR : ℝ := (100000 : ℝ)

def divLo (a b : ℤ) : ℤ := a / b
def divHi (a b : ℤ) : ℤ := (a + b - 1) / b
def mulLo (a b : ℤ) : ℤ := divLo (a * b) SZ
def mulHi (a b : ℤ) : ℤ := divHi (a * b) SZ

lemma divLo_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((divLo a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold divLo
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  have h := Int.ediv_mul_le a (ne_of_gt hb)
  exact_mod_cast h

lemma le_divHi (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divHi a b : ℤ) : ℝ) := by
  unfold divHi
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have hlt := Int.lt_ediv_add_one_mul_self (a + b - 1) hb
  have hle : a ≤ ((a + b - 1) / b) * b := by linarith
  exact_mod_cast hle

lemma mulLo_le (a b : ℤ) :
    ((mulLo a b : ℤ) : ℝ) / SR ≤ ((a : ℝ) / SR) * ((b : ℝ) / SR) := by
  unfold mulLo
  have h := divLo_le (a * b) (by decide : (0 : ℤ) < SZ)
  push_cast at h
  have h1 : ((divLo (a * b) SZ : ℤ) : ℝ) / SR ≤ ((a : ℝ) * (b : ℝ) / SR) / SR :=
    div_le_div_of_nonneg_right h (by norm_num)
  linarith [show ((a : ℝ) * (b : ℝ) / SR) / SR = ((a : ℝ) / SR) * ((b : ℝ) / SR) by ring]

lemma le_mulHi (a b : ℤ) :
    ((a : ℝ) / SR) * ((b : ℝ) / SR) ≤ ((mulHi a b : ℤ) : ℝ) / SR := by
  unfold mulHi
  have h := le_divHi (a * b) (by decide : (0 : ℤ) < SZ)
  push_cast at h
  have h1 : ((a : ℝ) * (b : ℝ) / SR) / SR ≤ ((divHi (a * b) SZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right h (by norm_num)
  linarith [show ((a : ℝ) * (b : ℝ) / SR) / SR = ((a : ℝ) / SR) * ((b : ℝ) / SR) by ring]

def pow8Lo (a : ℤ) : ℤ :=
  let b := mulLo a a
  let c := mulLo b b
  mulLo c c

def pow8Hi (a : ℤ) : ℤ :=
  let b := mulHi a a
  let c := mulHi b b
  mulHi c c

lemma pow8Lo_le {a : ℤ} (ha : 0 ≤ a) :
    ((pow8Lo a : ℤ) : ℝ) / SR ≤ ((a : ℝ) / SR) ^ 8 := by
  unfold pow8Lo
  dsimp only
  set b := mulLo a a
  set c := mulLo b b
  have hb0 : 0 ≤ b := Int.ediv_nonneg (mul_nonneg ha ha) (by decide)
  have hc0 : 0 ≤ c := Int.ediv_nonneg (mul_nonneg hb0 hb0) (by decide)
  have hb : ((b : ℤ) : ℝ) / SR ≤ ((a : ℝ) / SR) * ((a : ℝ) / SR) := mulLo_le a a
  have hc : ((c : ℤ) : ℝ) / SR ≤ ((b : ℝ) / SR) * ((b : ℝ) / SR) := mulLo_le b b
  have hd : ((mulLo c c : ℤ) : ℝ) / SR ≤ ((c : ℝ) / SR) * ((c : ℝ) / SR) := mulLo_le c c
  have hbr : (0 : ℝ) ≤ (b : ℝ) / SR := by positivity
  have hcr : (0 : ℝ) ≤ (c : ℝ) / SR := by positivity
  have hbb : ((b : ℝ) / SR) * ((b : ℝ) / SR) ≤ ((a : ℝ) / SR) ^ 4 := by
    have := mul_le_mul hb hb hbr (by positivity)
    linarith [show (((a : ℝ) / SR) * ((a : ℝ) / SR)) * (((a : ℝ) / SR) * ((a : ℝ) / SR)) = ((a : ℝ) / SR) ^ 4 by ring]
  have hcc : ((c : ℝ) / SR) * ((c : ℝ) / SR) ≤ ((a : ℝ) / SR) ^ 8 := by
    have hca : ((c : ℝ) / SR) ≤ ((a : ℝ) / SR) ^ 4 := le_trans hc hbb
    have := mul_le_mul hca hca hcr (by positivity)
    linarith [show ((a : ℝ) / SR) ^ 4 * ((a : ℝ) / SR) ^ 4 = ((a : ℝ) / SR) ^ 8 by ring]
  exact le_trans hd hcc

lemma le_pow8Hi {a : ℤ} (ha : 0 ≤ a) :
    ((a : ℝ) / SR) ^ 8 ≤ ((pow8Hi a : ℤ) : ℝ) / SR := by
  unfold pow8Hi
  dsimp only
  set b := mulHi a a
  set c := mulHi b b
  have hb : ((a : ℝ) / SR) * ((a : ℝ) / SR) ≤ ((b : ℤ) : ℝ) / SR := le_mulHi a a
  have hc : ((b : ℝ) / SR) * ((b : ℝ) / SR) ≤ ((c : ℤ) : ℝ) / SR := le_mulHi b b
  have hd : ((c : ℝ) / SR) * ((c : ℝ) / SR) ≤ ((mulHi c c : ℤ) : ℝ) / SR := le_mulHi c c
  have har : (0 : ℝ) ≤ (a : ℝ) / SR := by positivity
  have hbr : (0 : ℝ) ≤ (b : ℝ) / SR := le_trans (by positivity) hb
  have hbb : ((a : ℝ) / SR) ^ 4 ≤ ((b : ℝ) / SR) * ((b : ℝ) / SR) := by
    have := mul_le_mul hb hb (by positivity) hbr
    linarith [show (((a : ℝ) / SR) * ((a : ℝ) / SR)) * (((a : ℝ) / SR) * ((a : ℝ) / SR)) = ((a : ℝ) / SR) ^ 4 by ring]
  have hca : ((a : ℝ) / SR) ^ 4 ≤ ((c : ℝ) / SR) := le_trans hbb hc
  have hcr : (0 : ℝ) ≤ (c : ℝ) / SR := le_trans (by positivity) hca
  have hcc : ((a : ℝ) / SR) ^ 8 ≤ ((c : ℝ) / SR) * ((c : ℝ) / SR) := by
    have := mul_le_mul hca hca (by positivity) hcr
    linarith [show ((a : ℝ) / SR) ^ 4 * ((a : ℝ) / SR) ^ 4 = ((a : ℝ) / SR) ^ 8 by ring]
  exact le_trans hcc hd

def expUnitLoZ (q : ℤ) : ℤ :=
  let num := 720 * SZ ^ 6 + 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 + 120 * q ^ 3 * SZ ^ 3 +
    30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6
  divLo (num * SZ) (720 * SZ ^ 6)

def expUnitHiZ (q : ℤ) : ℤ :=
  let num := 49 * (720 * SZ ^ 6 + 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 + 120 * q ^ 3 * SZ ^ 3 +
    30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6) * SZ + 8 * q ^ 7
  divHi (num * SZ) (35280 * SZ ^ 7)

def expPosLoZ (q : ℤ) : ℤ := pow8Lo (expUnitLoZ (divLo q 8))
def expPosHiZ (q : ℤ) : ℤ := pow8Hi (expUnitHiZ (divHi q 8))
def expNegLoZ (q : ℤ) : ℤ := divLo (SZ * SZ) (expPosHiZ q)
def expNegHiZ (q : ℤ) : ℤ := divHi (SZ * SZ) (expPosLoZ q)

private lemma expPoly7_eq_sum (x : ℝ) :
    (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 : ℝ) =
      ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ) := by
  simp [Finset.sum_range_succ, Nat.factorial]

lemma SZ_le_expUnitLoZ {q : ℤ} (hq : 0 ≤ q) : SZ ≤ expUnitLoZ q := by
  unfold expUnitLoZ divLo
  rw [Int.le_ediv_iff_mul_le (by decide)]
  have h1 : 0 ≤ 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 + 120 * q ^ 3 * SZ ^ 3 +
      30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6 := by positivity
  nlinarith

lemma SZ_le_pow8Lo {a : ℤ} (ha : SZ ≤ a) : SZ ≤ pow8Lo a := by
  unfold pow8Lo mulLo divLo
  have hstep : ∀ x : ℤ, SZ ≤ x → SZ ≤ (x * x) / SZ := by
    intro x hx
    rw [Int.le_ediv_iff_mul_le (by decide)]
    nlinarith
  exact hstep _ (hstep _ (hstep a ha))

lemma expPosLoZ_pos {q : ℤ} (hq : 0 ≤ q) : 0 < expPosLoZ q := by
  have hq8 : 0 ≤ divLo q 8 := Int.ediv_nonneg hq (by decide)
  have h1 := SZ_le_pow8Lo (SZ_le_expUnitLoZ hq8)
  have hS : (0 : ℤ) < SZ := by decide
  exact lt_of_lt_of_le hS h1

lemma expUnitLoZ_le_exp {q : ℤ} (hq : 0 ≤ q) :
    ((expUnitLoZ q : ℤ) : ℝ) / SR ≤ Real.exp ((q : ℝ) / SR) := by
  unfold expUnitLoZ
  have hdiv := divLo_le ((720 * SZ ^ 6 + 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 +
    120 * q ^ 3 * SZ ^ 3 + 30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6) * SZ)
    (b := 720 * SZ ^ 6) (by decide)
  have h1 : ((divLo ((720 * SZ ^ 6 + 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 +
      120 * q ^ 3 * SZ ^ 3 + 30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6) * SZ) (720 * SZ ^ 6) : ℤ) : ℝ) / SR ≤
      1 + ((q : ℝ) / SR) + ((q : ℝ) / SR) ^ 2 / 2 + ((q : ℝ) / SR) ^ 3 / 6 +
      ((q : ℝ) / SR) ^ 4 / 24 + ((q : ℝ) / SR) ^ 5 / 120 + ((q : ℝ) / SR) ^ 6 / 720 := by
    have h2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ SR)
    refine le_trans h2 ?_
    push_cast
    exact le_of_eq (by ring)
  have hsum := Real.sum_le_exp_of_nonneg (x := (q : ℝ) / SR) (by positivity) 7
  rw [← expPoly7_eq_sum] at hsum
  linarith

lemma exp_le_expUnitHiZ {q : ℤ} (hq0 : 0 ≤ q) (hq1 : q ≤ SZ) :
    Real.exp ((q : ℝ) / SR) ≤ ((expUnitHiZ q : ℤ) : ℝ) / SR := by
  unfold expUnitHiZ
  have hdiv := le_divHi ((49 * (720 * SZ ^ 6 + 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 +
    120 * q ^ 3 * SZ ^ 3 + 30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6) * SZ + 8 * q ^ 7) * SZ)
    (b := 35280 * SZ ^ 7) (by decide)
  have h1 : (1 + ((q : ℝ) / SR) + ((q : ℝ) / SR) ^ 2 / 2 + ((q : ℝ) / SR) ^ 3 / 6 +
      ((q : ℝ) / SR) ^ 4 / 24 + ((q : ℝ) / SR) ^ 5 / 120 + ((q : ℝ) / SR) ^ 6 / 720) +
      ((q : ℝ) / SR) ^ 7 * ((7 : ℕ) + 1) / ((7 : ℕ).factorial * (7 : ℕ)) ≤
      ((divHi ((49 * (720 * SZ ^ 6 + 720 * q * SZ ^ 5 + 360 * q ^ 2 * SZ ^ 4 +
        120 * q ^ 3 * SZ ^ 3 + 30 * q ^ 4 * SZ ^ 2 + 6 * q ^ 5 * SZ + q ^ 6) * SZ + 8 * q ^ 7) * SZ)
        (35280 * SZ ^ 7) : ℤ) : ℝ) / SR := by
    have h2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ SR)
    refine le_trans ?_ h2
    have hfac : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hfac]
    push_cast
    exact le_of_eq (by ring)
  have hqr : (q : ℝ) / SR ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have hcast : (q : ℝ) ≤ (SZ : ℝ) := by exact_mod_cast hq1
    simpa [SZ] using hcast
  have hb := Real.exp_bound' (x := (q : ℝ) / SR) (by positivity) hqr (n := 7) (by omega)
  rw [← expPoly7_eq_sum] at hb
  linarith

lemma expPosLoZ_le_exp {q : ℤ} (hq : 0 ≤ q) :
    ((expPosLoZ q : ℤ) : ℝ) / SR ≤ Real.exp ((q : ℝ) / SR) := by
  unfold expPosLoZ
  set q8 := divLo q 8
  have hq8_nn : 0 ≤ q8 := Int.ediv_nonneg hq (by decide)
  have ha_nn : 0 ≤ expUnitLoZ q8 := le_trans (by decide) (SZ_le_expUnitLoZ hq8_nn)
  have h1 := pow8Lo_le ha_nn
  have h2 := expUnitLoZ_le_exp hq8_nn
  have hpow := pow_le_pow_left₀ (by positivity) h2 8
  rw [← Real.exp_nat_mul] at hpow
  have h3 : (8 : ℕ) * ((q8 : ℝ) / SR) ≤ (q : ℝ) / SR := by
    have hdiv := divLo_le q (by decide : (0 : ℤ) < 8)
    push_cast at hdiv ⊢
    linarith
  exact le_trans (le_trans h1 hpow) (Real.exp_le_exp.mpr h3)

lemma exp_le_expPosHiZ {q : ℤ} (hq0 : 0 ≤ q) (hq8 : q ≤ 8 * SZ) :
    Real.exp ((q : ℝ) / SR) ≤ ((expPosHiZ q : ℤ) : ℝ) / SR := by
  unfold expPosHiZ
  set q8 := divHi q 8
  have hq8_nn : 0 ≤ q8 := Int.ediv_nonneg (by omega) (by decide)
  have hq8_le : q8 ≤ SZ := by
    unfold q8 divHi
    omega
  have h1 := exp_le_expUnitHiZ hq8_nn hq8_le
  have ha_nn : 0 ≤ expUnitHiZ q8 := by
    have hpos : (0 : ℝ) < ((expUnitHiZ q8 : ℤ) : ℝ) / SR := lt_of_lt_of_le (Real.exp_pos _) h1
    have hpos' : (0 : ℝ) < (expUnitHiZ q8 : ℝ) := by linarith
    have : (0 : ℤ) < expUnitHiZ q8 := by exact_mod_cast hpos'
    omega
  have h2 := le_pow8Hi ha_nn
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h1 8
  rw [← Real.exp_nat_mul] at hpow
  have h3 : (q : ℝ) / SR ≤ (8 : ℕ) * ((q8 : ℝ) / SR) := by
    have hdiv := le_divHi q (by decide : (0 : ℤ) < 8)
    push_cast at hdiv ⊢
    linarith
  exact le_trans (le_trans (Real.exp_le_exp.mpr h3) hpow) h2

lemma expNegLoZ_le_exp_neg {q : ℤ} (hq0 : 0 ≤ q) (hq8 : q ≤ 8 * SZ) :
    ((expNegLoZ q : ℤ) : ℝ) / SR ≤ Real.exp (-((q : ℝ) / SR)) := by
  unfold expNegLoZ
  have hhi := exp_le_expPosHiZ hq0 hq8
  have hhi_pos_r : (0 : ℝ) < (expPosHiZ q : ℝ) := by
    have : (0 : ℝ) < ((expPosHiZ q : ℤ) : ℝ) / SR := lt_of_lt_of_le (Real.exp_pos _) hhi
    linarith
  have hhi_pos : (0 : ℤ) < expPosHiZ q := by exact_mod_cast hhi_pos_r
  have hdiv := divLo_le (SZ * SZ) hhi_pos
  have h1 : ((divLo (SZ * SZ) (expPosHiZ q) : ℤ) : ℝ) / SR ≤ (((expPosHiZ q : ℤ) : ℝ) / SR)⁻¹ := by
    have h2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ SR)
    refine le_trans h2 ?_
    push_cast
    field_simp [hhi_pos_r.ne']
    exact le_rfl
  have hinv : (((expPosHiZ q : ℤ) : ℝ) / SR)⁻¹ ≤ (Real.exp ((q : ℝ) / SR))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  rw [← Real.exp_neg] at hinv
  exact le_trans h1 hinv

lemma exp_neg_le_expNegHiZ {q : ℤ} (hq0 : 0 ≤ q) :
    Real.exp (-((q : ℝ) / SR)) ≤ ((expNegHiZ q : ℤ) : ℝ) / SR := by
  unfold expNegHiZ
  have hlo := expPosLoZ_le_exp hq0
  have hlo_pos : (0 : ℤ) < expPosLoZ q := expPosLoZ_pos hq0
  have hlo_pos_r : (0 : ℝ) < (expPosLoZ q : ℝ) := by exact_mod_cast hlo_pos
  have hdiv := le_divHi (SZ * SZ) hlo_pos
  have h1 : (((expPosLoZ q : ℤ) : ℝ) / SR)⁻¹ ≤ ((divHi (SZ * SZ) (expPosLoZ q) : ℤ) : ℝ) / SR := by
    have h2 := div_le_div_of_nonneg_right hdiv (by norm_num : (0 : ℝ) ≤ SR)
    refine le_trans ?_ h2
    push_cast
    field_simp [hlo_pos_r.ne']
    exact le_rfl
  have hinv : (Real.exp ((q : ℝ) / SR))⁻¹ ≤ (((expPosLoZ q : ℤ) : ℝ) / SR)⁻¹ :=
    inv_anti₀ (by positivity) hlo
  rw [← Real.exp_neg] at hinv
  exact le_trans hinv h1

def piLoZ : ℤ := 314150
def piHiZ : ℤ := 314160

lemma piLoZ_le_pi : (piLoZ : ℝ) / SR ≤ Real.pi := by
  unfold piLoZ; norm_num; linarith [Real.pi_gt_d4]

lemma pi_le_piHiZ : Real.pi ≤ (piHiZ : ℝ) / SR := by
  unfold piHiZ; norm_num; linarith [Real.pi_lt_d4]

def sinQLoZ (m : ℕ) : ℤ :=
  if m = 0 then 0
  else if m = 8 then SZ
  else if m ≤ 4 then
    let x := divLo ((m : ℤ) * piLoZ) 16
    let num := 5040 * x * SZ ^ 6 - 840 * x ^ 3 * SZ ^ 4 + 42 * x ^ 5 * SZ ^ 2 - x ^ 7
    divLo num (5040 * SZ ^ 6)
  else
    let y := divHi (((8 - m : ℕ) : ℤ) * piHiZ) 16
    let num := 720 * SZ ^ 6 - 360 * y ^ 2 * SZ ^ 4 + 30 * y ^ 4 * SZ ^ 2 - y ^ 6
    divLo (num * SZ) (720 * SZ ^ 6)

def sinQHiZ (m : ℕ) : ℤ :=
  if m = 0 then 0
  else if m = 8 then SZ
  else if m ≤ 4 then
    let x := divHi ((m : ℤ) * piHiZ) 16
    let num := 120 * x * SZ ^ 4 - 20 * x ^ 3 * SZ ^ 2 + x ^ 5
    divHi num (120 * SZ ^ 4)
  else
    let y := divLo (((8 - m : ℕ) : ℤ) * piLoZ) 16
    let num := 24 * SZ ^ 4 - 12 * y ^ 2 * SZ ^ 2 + y ^ 4
    divHi (num * SZ) (24 * SZ ^ 4)

lemma sinQLoZ_le_sin {m : ℕ} (hm : m ≤ 8) :
    ((sinQLoZ m : ℤ) : ℝ) / SR ≤ Real.sin ((m : ℝ) * Real.pi / 16) := by
  unfold sinQLoZ
  split_ifs with h0 h8 h4
  · subst h0; simp
  · subst h8; simp [show (8 : ℝ) * Real.pi / 16 = Real.pi / 2 by ring]
  · set x := divLo ((m : ℤ) * piLoZ) 16
    have hx_nn : 0 ≤ x := Int.ediv_nonneg (by unfold piLoZ; positivity) (by decide)
    have hx_le : (x : ℝ) / SR ≤ (m : ℝ) * Real.pi / 16 := by
      have hd := divLo_le ((m : ℤ) * piLoZ) (by decide : (0 : ℤ) < 16)
      have h1 : (x : ℝ) / SR ≤ ((m : ℝ) * ((piLoZ : ℝ) / SR)) / 16 := by
        have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
        push_cast at this
        linarith [show ((m : ℝ) * (piLoZ : ℝ) / 16) / SR = ((m : ℝ) * ((piLoZ : ℝ) / SR)) / 16 by ring]
      have h2 : ((m : ℝ) * ((piLoZ : ℝ) / SR)) / 16 ≤ (m : ℝ) * Real.pi / 16 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith [piLoZ_le_pi]
      linarith
    have hmpi : (m : ℝ) * Real.pi / 16 ≤ Real.pi / 2 := by
      have hm4 : (m : ℝ) ≤ 4 := by exact_mod_cast h4
      nlinarith [Real.pi_pos]
    have hsin_mono : Real.sin ((x : ℝ) / SR) ≤ Real.sin ((m : ℝ) * Real.pi / 16) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, show (0 : ℝ) ≤ (x : ℝ) / SR by positivity]) hmpi hx_le
    have hpoly := poly7_le_sin (x := (x : ℝ) / SR) (by positivity)
    have hd2 := divLo_le (5040 * x * SZ ^ 6 - 840 * x ^ 3 * SZ ^ 4 + 42 * x ^ 5 * SZ ^ 2 - x ^ 7)
      (b := 5040 * SZ ^ 6) (by decide)
    have hfl : ((divLo (5040 * x * SZ ^ 6 - 840 * x ^ 3 * SZ ^ 4 + 42 * x ^ 5 * SZ ^ 2 - x ^ 7) (5040 * SZ ^ 6) : ℤ) : ℝ) / SR ≤
        ((x : ℝ) / SR) - ((x : ℝ) / SR) ^ 3 / 6 + ((x : ℝ) / SR) ^ 5 / 120 - ((x : ℝ) / SR) ^ 7 / 5040 := by
      have := div_le_div_of_nonneg_right hd2 (by norm_num : (0 : ℝ) ≤ SR)
      refine le_trans this ?_
      push_cast
      exact le_of_eq (by ring)
    linarith
  · set y := divHi (((8 - m : ℕ) : ℤ) * piHiZ) 16
    have hy_nn : 0 ≤ y := Int.ediv_nonneg (by unfold piHiZ; omega) (by decide)
    have hcos_eq : Real.sin ((m : ℝ) * Real.pi / 16) = Real.cos (((8 - m : ℕ) : ℝ) * Real.pi / 16) := by
      rw [← Real.sin_pi_div_two_sub]
      congr 1
      have h8m : ((8 - m : ℕ) : ℝ) = 8 - (m : ℝ) := by
        rw [Nat.cast_sub hm]; norm_num
      rw [h8m]; ring
    rw [hcos_eq]
    have hy_ge : ((8 - m : ℕ) : ℝ) * Real.pi / 16 ≤ (y : ℝ) / SR := by
      have hd := le_divHi (((8 - m : ℕ) : ℤ) * piHiZ) (by decide : (0 : ℤ) < 16)
      have h1 : (((8 - m : ℕ) : ℝ) * ((piHiZ : ℝ) / SR)) / 16 ≤ (y : ℝ) / SR := by
        have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
        push_cast at this
        linarith [show (((8 - m : ℕ) : ℝ) * (piHiZ : ℝ) / 16) / SR = (((8 - m : ℕ) : ℝ) * ((piHiZ : ℝ) / SR)) / 16 by ring]
      have h2 : ((8 - m : ℕ) : ℝ) * Real.pi / 16 ≤ (((8 - m : ℕ) : ℝ) * ((piHiZ : ℝ) / SR)) / 16 := by
        have h0' : (0 : ℝ) ≤ ((8 - m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [pi_le_piHiZ]
      linarith
    have hy_pi : (y : ℝ) / SR ≤ Real.pi := by
      have hy_le : y ≤ 60000 := by
        have hm5 : (8 - m : ℕ) ≤ 3 := by omega
        unfold y divHi piHiZ
        omega
      have hyr : (y : ℝ) / SR ≤ 0.6 := by
        have : (y : ℝ) ≤ 60000 := by exact_mod_cast hy_le
        linarith
      linarith [Real.pi_gt_three]
    have hcos_anti : Real.cos ((y : ℝ) / SR) ≤ Real.cos (((8 - m : ℕ) : ℝ) * Real.pi / 16) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hy_pi hy_ge
    have hpoly := poly6_le_cos (x := (y : ℝ) / SR) (by positivity)
    have hd2 := divLo_le ((720 * SZ ^ 6 - 360 * y ^ 2 * SZ ^ 4 + 30 * y ^ 4 * SZ ^ 2 - y ^ 6) * SZ)
      (b := 720 * SZ ^ 6) (by decide)
    have hfl : ((divLo ((720 * SZ ^ 6 - 360 * y ^ 2 * SZ ^ 4 + 30 * y ^ 4 * SZ ^ 2 - y ^ 6) * SZ) (720 * SZ ^ 6) : ℤ) : ℝ) / SR ≤
        1 - ((y : ℝ) / SR) ^ 2 / 2 + ((y : ℝ) / SR) ^ 4 / 24 - ((y : ℝ) / SR) ^ 6 / 720 := by
      have := div_le_div_of_nonneg_right hd2 (by norm_num : (0 : ℝ) ≤ SR)
      refine le_trans this ?_
      push_cast
      exact le_of_eq (by ring)
    linarith

lemma sin_le_sinQHiZ {m : ℕ} (hm : m ≤ 8) :
    Real.sin ((m : ℝ) * Real.pi / 16) ≤ ((sinQHiZ m : ℤ) : ℝ) / SR := by
  unfold sinQHiZ
  split_ifs with h0 h8 h4
  · subst h0; simp
  · subst h8; simp [show (8 : ℝ) * Real.pi / 16 = Real.pi / 2 by ring]
  · set x := divHi ((m : ℤ) * piHiZ) 16
    have hx_nn : 0 ≤ x := Int.ediv_nonneg (by unfold piHiZ; omega) (by decide)
    have hx_ge : (m : ℝ) * Real.pi / 16 ≤ (x : ℝ) / SR := by
      have hd := le_divHi ((m : ℤ) * piHiZ) (by decide : (0 : ℤ) < 16)
      have h1 : ((m : ℝ) * ((piHiZ : ℝ) / SR)) / 16 ≤ (x : ℝ) / SR := by
        have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
        push_cast at this
        linarith [show ((m : ℝ) * (piHiZ : ℝ) / 16) / SR = ((m : ℝ) * ((piHiZ : ℝ) / SR)) / 16 by ring]
      have h2 : (m : ℝ) * Real.pi / 16 ≤ ((m : ℝ) * ((piHiZ : ℝ) / SR)) / 16 := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith [pi_le_piHiZ]
      linarith
    have hx_pi : (x : ℝ) / SR ≤ Real.pi / 2 := by
      have hx_le : x ≤ 80000 := by
        unfold x divHi piHiZ
        omega
      have hxr : (x : ℝ) / SR ≤ 0.8 := by
        have : (x : ℝ) ≤ 80000 := by exact_mod_cast hx_le
        linarith
      linarith [Real.pi_gt_three]
    have hsin_mono : Real.sin ((m : ℝ) * Real.pi / 16) ≤ Real.sin ((x : ℝ) / SR) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, show (0 : ℝ) ≤ (m : ℝ) * Real.pi / 16 by positivity]) hx_pi hx_ge
    have hpoly := sin_le_poly5 (x := (x : ℝ) / SR) (by positivity)
    have hd2 := le_divHi (120 * x * SZ ^ 4 - 20 * x ^ 3 * SZ ^ 2 + x ^ 5)
      (b := 120 * SZ ^ 4) (by decide)
    have hce : ((x : ℝ) / SR) - ((x : ℝ) / SR) ^ 3 / 6 + ((x : ℝ) / SR) ^ 5 / 120 ≤
        ((divHi (120 * x * SZ ^ 4 - 20 * x ^ 3 * SZ ^ 2 + x ^ 5) (120 * SZ ^ 4) : ℤ) : ℝ) / SR := by
      have := div_le_div_of_nonneg_right hd2 (by norm_num : (0 : ℝ) ≤ SR)
      refine le_trans ?_ this
      push_cast
      exact le_of_eq (by ring)
    linarith
  · set y := divLo (((8 - m : ℕ) : ℤ) * piLoZ) 16
    have hy_nn : 0 ≤ y := Int.ediv_nonneg (by unfold piLoZ; positivity) (by decide)
    have hcos_eq : Real.sin ((m : ℝ) * Real.pi / 16) = Real.cos (((8 - m : ℕ) : ℝ) * Real.pi / 16) := by
      rw [← Real.sin_pi_div_two_sub]
      congr 1
      have h8m : ((8 - m : ℕ) : ℝ) = 8 - (m : ℝ) := by
        rw [Nat.cast_sub hm]; norm_num
      rw [h8m]; ring
    rw [hcos_eq]
    have hy_le : (y : ℝ) / SR ≤ ((8 - m : ℕ) : ℝ) * Real.pi / 16 := by
      have hd := divLo_le (((8 - m : ℕ) : ℤ) * piLoZ) (by decide : (0 : ℤ) < 16)
      have h1 : (y : ℝ) / SR ≤ (((8 - m : ℕ) : ℝ) * ((piLoZ : ℝ) / SR)) / 16 := by
        have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
        push_cast at this
        linarith [show (((8 - m : ℕ) : ℝ) * (piLoZ : ℝ) / 16) / SR = (((8 - m : ℕ) : ℝ) * ((piLoZ : ℝ) / SR)) / 16 by ring]
      have h2 : (((8 - m : ℕ) : ℝ) * ((piLoZ : ℝ) / SR)) / 16 ≤ ((8 - m : ℕ) : ℝ) * Real.pi / 16 := by
        have h0' : (0 : ℝ) ≤ ((8 - m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [piLoZ_le_pi]
      linarith
    have hy_pi : ((8 - m : ℕ) : ℝ) * Real.pi / 16 ≤ Real.pi := by
      have hm5 : (8 - m : ℕ) ≤ 3 := by omega
      have hm5r : ((8 - m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hm5
      nlinarith [Real.pi_pos]
    have hcos_anti : Real.cos (((8 - m : ℕ) : ℝ) * Real.pi / 16) ≤ Real.cos ((y : ℝ) / SR) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hy_pi hy_le
    have hpoly := cos_le_poly4 (x := (y : ℝ) / SR) (by positivity)
    have hd2 := le_divHi ((24 * SZ ^ 4 - 12 * y ^ 2 * SZ ^ 2 + y ^ 4) * SZ)
      (b := 24 * SZ ^ 4) (by decide)
    have hce : 1 - ((y : ℝ) / SR) ^ 2 / 2 + ((y : ℝ) / SR) ^ 4 / 24 ≤
        ((divHi ((24 * SZ ^ 4 - 12 * y ^ 2 * SZ ^ 2 + y ^ 4) * SZ) (24 * SZ ^ 4) : ℤ) : ℝ) / SR := by
      have := div_le_div_of_nonneg_right hd2 (by norm_num : (0 : ℝ) ≤ SR)
      refine le_trans ?_ this
      push_cast
      exact le_of_eq (by ring)
    linarith

def sinKLoZ (k : ℕ) : ℤ :=
  let r := k % 32
  if r ≤ 8 then sinQLoZ r
  else if r ≤ 16 then sinQLoZ (16 - r)
  else if r ≤ 24 then -sinQHiZ (r - 16)
  else -sinQHiZ (32 - r)

def sinKHiZ (k : ℕ) : ℤ :=
  let r := k % 32
  if r ≤ 8 then sinQHiZ r
  else if r ≤ 16 then sinQHiZ (16 - r)
  else if r ≤ 24 then -sinQLoZ (r - 16)
  else -sinQLoZ (32 - r)

private lemma sin_k_mod32 (k : ℕ) :
    Real.sin ((k : ℝ) * Real.pi / 16) = Real.sin (((k % 32 : ℕ) : ℝ) * Real.pi / 16) := by
  have hmod : k = 32 * (k / 32) + k % 32 := (Nat.div_add_mod k 32).symm
  have hr : (k : ℝ) * Real.pi / 16 = ((k % 32 : ℕ) : ℝ) * Real.pi / 16 + ((k / 32 : ℕ) : ℝ) * (2 * Real.pi) := by
    have : (k : ℝ) = 32 * (k / 32 : ℕ) + (k % 32 : ℕ) := by exact_mod_cast hmod
    rw [this]; ring
  rw [hr, Real.sin_add_nat_mul_two_pi]

lemma sinKLoZ_le_sin (k : ℕ) :
    ((sinKLoZ k : ℤ) : ℝ) / SR ≤ Real.sin ((k : ℝ) * Real.pi / 16) := by
  rw [sin_k_mod32 k]
  unfold sinKLoZ
  dsimp only
  set r := k % 32
  have hr : r < 32 := Nat.mod_lt k (by omega)
  split_ifs with h8 h16 h24
  · exact sinQLoZ_le_sin h8
  · have heq : (r : ℝ) * Real.pi / 16 = Real.pi - ((16 - r : ℕ) : ℝ) * Real.pi / 16 := by
      rw [Nat.cast_sub h16]; norm_num; ring
    rw [heq, Real.sin_pi_sub]
    exact sinQLoZ_le_sin (by omega)
  · have heq : (r : ℝ) * Real.pi / 16 = ((r - 16 : ℕ) : ℝ) * Real.pi / 16 + Real.pi := by
      rw [Nat.cast_sub (by omega : 16 ≤ r)]; norm_num; ring
    rw [heq, Real.sin_add_pi, Int.cast_neg, neg_div]
    linarith [sin_le_sinQHiZ (m := r - 16) (by omega)]
  · have heq : (r : ℝ) * Real.pi / 16 = -(((32 - r : ℕ) : ℝ) * Real.pi / 16) + 2 * Real.pi := by
      rw [Nat.cast_sub (by omega : r ≤ 32)]; norm_num; ring
    rw [heq, Real.sin_add_two_pi, Real.sin_neg, Int.cast_neg, neg_div]
    linarith [sin_le_sinQHiZ (m := 32 - r) (by omega)]

lemma sin_le_sinKHiZ (k : ℕ) :
    Real.sin ((k : ℝ) * Real.pi / 16) ≤ ((sinKHiZ k : ℤ) : ℝ) / SR := by
  rw [sin_k_mod32 k]
  unfold sinKHiZ
  dsimp only
  set r := k % 32
  have hr : r < 32 := Nat.mod_lt k (by omega)
  split_ifs with h8 h16 h24
  · exact sin_le_sinQHiZ h8
  · have heq : (r : ℝ) * Real.pi / 16 = Real.pi - ((16 - r : ℕ) : ℝ) * Real.pi / 16 := by
      rw [Nat.cast_sub h16]; norm_num; ring
    rw [heq, Real.sin_pi_sub]
    exact sin_le_sinQHiZ (by omega)
  · have heq : (r : ℝ) * Real.pi / 16 = ((r - 16 : ℕ) : ℝ) * Real.pi / 16 + Real.pi := by
      rw [Nat.cast_sub (by omega : 16 ≤ r)]; norm_num; ring
    rw [heq, Real.sin_add_pi, Int.cast_neg, neg_div]
    linarith [sinQLoZ_le_sin (m := r - 16) (by omega)]
  · have heq : (r : ℝ) * Real.pi / 16 = -(((32 - r : ℕ) : ℝ) * Real.pi / 16) + 2 * Real.pi := by
      rw [Nat.cast_sub (by omega : r ≤ 32)]; norm_num; ring
    rw [heq, Real.sin_add_two_pi, Real.sin_neg, Int.cast_neg, neg_div]
    linarith [sinQLoZ_le_sin (m := 32 - r) (by omega)]

def negPLoZ (k : ℕ) : ℤ :=
  let u := divLo ((k : ℤ) * piLoZ) 56
  divLo (piLoZ * expPosLoZ u - 3 * u * SZ) (4 * SZ)

def negPHiZ (k : ℕ) : ℤ :=
  let u := divHi ((k : ℤ) * piHiZ) 56
  divHi (piHiZ * expPosHiZ u - 3 * u * SZ) (4 * SZ)

def hHiZ (k : ℕ) : ℤ := expNegHiZ (negPLoZ k)
def hLoZ (k : ℕ) : ℤ := expNegLoZ (negPHiZ k)

def sliceUpperZ (j : ℕ) : ℤ :=
  let dsHi := sinKHiZ (j + 1) - sinKLoZ j
  if j < 8 ∨ 24 ≤ j then hHiZ j * dsHi else hLoZ (j + 1) * dsHi

def blockSumZ (start : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => blockSumZ start k + sliceUpperZ (start + k)

private lemma blockSumZ_add (a b c : ℕ) :
    blockSumZ a (b + c) = blockSumZ a b + blockSumZ (a + b) c := by
  induction c with
  | zero => simp [blockSumZ]
  | succ k ih =>
    rw [Nat.add_succ, blockSumZ, blockSumZ, ih]
    have : a + (b + k) = a + b + k := by omega
    rw [this]; ring

private lemma blockSumZ_eq_finset_sum (n : ℕ) :
    blockSumZ 0 n = ∑ j ∈ Finset.range n, sliceUpperZ j := by
  induction n with
  | zero => simp [blockSumZ]
  | succ k ih =>
    rw [blockSumZ, Finset.sum_range_succ, ih, zero_add]

private lemma cert_negPLoZ_nonneg_bool :
    (List.range 41).all (fun k => decide (0 ≤ negPLoZ k)) = true := by decide

private lemma cert_negPHiZ_bounds_bool :
    (List.range 41).all (fun k => decide (0 ≤ negPHiZ k ∧ negPHiZ k ≤ 8 * SZ)) = true := by decide

private lemma cert_uHiZ_le_eight_bool :
    (List.range 41).all (fun k => decide (divHi ((k : ℤ) * piHiZ) 56 ≤ 8 * SZ)) = true := by decide

private lemma cert_dsHiZ_neg_bool :
    (List.range 40).all (fun j => decide (¬(j < 8 ∨ 24 ≤ j) → sinKHiZ (j + 1) - sinKLoZ j ≤ 0)) = true := by decide

private lemma cert_block0 : blockSumZ 0 10 = 4187445474 := by decide
private lemma cert_block1 : blockSumZ 10 10 = -4669972972 := by decide
private lemma cert_block2 : blockSumZ 20 10 = 13207492 := by decide
private lemma cert_block3 : blockSumZ 30 10 = 385597689 := by decide

private lemma cert_sumZ_eq : blockSumZ 0 40 = -83722317 := by
  have h1 : blockSumZ 0 40 = blockSumZ 0 10 + blockSumZ 10 30 := blockSumZ_add 0 10 30
  have h2 : blockSumZ 10 30 = blockSumZ 10 10 + blockSumZ 20 20 := blockSumZ_add 10 10 20
  have h3 : blockSumZ 20 20 = blockSumZ 20 10 + blockSumZ 30 10 := blockSumZ_add 20 10 10
  rw [h1, h2, h3, cert_block0, cert_block1, cert_block2, cert_block3]
  norm_num

private lemma cert_negPLoZ_nonneg {k : ℕ} (hk : k ≤ 40) : 0 ≤ negPLoZ k := by
  have h := List.all_eq_true.mp cert_negPLoZ_nonneg_bool k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private lemma cert_negPHiZ_bounds {k : ℕ} (hk : k ≤ 40) : 0 ≤ negPHiZ k ∧ negPHiZ k ≤ 8 * SZ := by
  have h := List.all_eq_true.mp cert_negPHiZ_bounds_bool k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private lemma cert_uHiZ_le_eight {k : ℕ} (hk : k ≤ 40) : divHi ((k : ℤ) * piHiZ) 56 ≤ 8 * SZ := by
  have h := List.all_eq_true.mp cert_uHiZ_le_eight_bool k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private lemma cert_dsHiZ_neg {j : ℕ} (hj : j < 40) (h : ¬(j < 8 ∨ 24 ≤ j)) :
    sinKHiZ (j + 1) - sinKLoZ j ≤ 0 := by
  have h' := List.all_eq_true.mp cert_dsHiZ_neg_bool j (List.mem_range.mpr hj)
  exact (of_decide_eq_true h') h

lemma hKern_le_hHiZ {k : ℕ} (hk : k ≤ 40) :
    hKern ((k : ℝ) * Real.pi / 56) ≤ ((hHiZ k : ℤ) : ℝ) / SR := by
  set u := divLo ((k : ℤ) * piLoZ) 56
  have hu_nn : 0 ≤ u := Int.ediv_nonneg (by unfold piLoZ; positivity) (by decide)
  have hu_le : (u : ℝ) / SR ≤ (k : ℝ) * Real.pi / 56 := by
    have hd := divLo_le ((k : ℤ) * piLoZ) (by decide : (0 : ℤ) < 56)
    have h1 : (u : ℝ) / SR ≤ ((k : ℝ) * ((piLoZ : ℝ) / SR)) / 56 := by
      have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
      push_cast at this
      linarith [show ((k : ℝ) * (piLoZ : ℝ) / 56) / SR = ((k : ℝ) * ((piLoZ : ℝ) / SR)) / 56 by ring]
    have h2 : ((k : ℝ) * ((piLoZ : ℝ) / SR)) / 56 ≤ (k : ℝ) * Real.pi / 56 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [piLoZ_le_pi]
    linarith
  have h1 : hKern ((k : ℝ) * Real.pi / 56) ≤ hKern ((u : ℝ) / SR) :=
    hKern_antitoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) hu_le
  have hexp : ((expPosLoZ u : ℤ) : ℝ) / SR ≤ Real.exp ((u : ℝ) / SR) := expPosLoZ_le_exp hu_nn
  have h2 : hKern ((u : ℝ) / SR) ≤ Real.exp (-((negPLoZ k : ℤ) : ℝ) / SR) := by
    unfold hKern
    apply Real.exp_le_exp.mpr
    have hd := divLo_le (piLoZ * expPosLoZ u - 3 * u * SZ) (by decide : (0 : ℤ) < 4 * SZ)
    have hnegp : ((negPLoZ k : ℤ) : ℝ) / SR ≤
        ((piLoZ : ℝ) / SR) / 4 * (((expPosLoZ u : ℤ) : ℝ) / SR) - (3 / 4 : ℝ) * ((u : ℝ) / SR) := by
      unfold negPLoZ
      have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
      refine le_trans this ?_
      push_cast
      exact le_of_eq (by ring)
    have hmul : ((piLoZ : ℝ) / SR) / 4 * (((expPosLoZ u : ℤ) : ℝ) / SR) ≤
        Real.pi / 4 * Real.exp ((u : ℝ) / SR) := by
      have hlo_nn : (0 : ℝ) ≤ ((expPosLoZ u : ℤ) : ℝ) / SR := by
        have := expPosLoZ_pos hu_nn; positivity
      have hpi_nn : (0 : ℝ) ≤ ((piLoZ : ℝ) / SR) / 4 := by unfold piLoZ; positivity
      exact mul_le_mul (by linarith [piLoZ_le_pi]) hexp hlo_nn (by linarith [Real.pi_pos])
    linarith
  have h3 : Real.exp (-((negPLoZ k : ℤ) : ℝ) / SR) ≤ ((hHiZ k : ℤ) : ℝ) / SR := by
    rw [show -((negPLoZ k : ℤ) : ℝ) / SR = -(((negPLoZ k : ℤ) : ℝ) / SR) by ring]
    exact exp_neg_le_expNegHiZ (cert_negPLoZ_nonneg hk)
  linarith

lemma hLoZ_le_hKern {k : ℕ} (hk : k ≤ 40) :
    ((hLoZ k : ℤ) : ℝ) / SR ≤ hKern ((k : ℝ) * Real.pi / 56) := by
  set u := divHi ((k : ℤ) * piHiZ) 56
  have hu_nn : 0 ≤ u := Int.ediv_nonneg (by unfold piHiZ; omega) (by decide)
  have hu_ge : (k : ℝ) * Real.pi / 56 ≤ (u : ℝ) / SR := by
    have hd := le_divHi ((k : ℤ) * piHiZ) (by decide : (0 : ℤ) < 56)
    have h1 : ((k : ℝ) * ((piHiZ : ℝ) / SR)) / 56 ≤ (u : ℝ) / SR := by
      have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
      push_cast at this
      linarith [show ((k : ℝ) * (piHiZ : ℝ) / 56) / SR = ((k : ℝ) * ((piHiZ : ℝ) / SR)) / 56 by ring]
    have h2 : (k : ℝ) * Real.pi / 56 ≤ ((k : ℝ) * ((piHiZ : ℝ) / SR)) / 56 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [pi_le_piHiZ]
    linarith
  have h1 : hKern ((u : ℝ) / SR) ≤ hKern ((k : ℝ) * Real.pi / 56) :=
    hKern_antitoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) hu_ge
  have hexp : Real.exp ((u : ℝ) / SR) ≤ ((expPosHiZ u : ℤ) : ℝ) / SR :=
    exp_le_expPosHiZ hu_nn (cert_uHiZ_le_eight hk)
  have h2 : Real.exp (-((negPHiZ k : ℤ) : ℝ) / SR) ≤ hKern ((u : ℝ) / SR) := by
    unfold hKern
    apply Real.exp_le_exp.mpr
    have hd := le_divHi (piHiZ * expPosHiZ u - 3 * u * SZ) (by decide : (0 : ℤ) < 4 * SZ)
    have hnegp : ((piHiZ : ℝ) / SR) / 4 * (((expPosHiZ u : ℤ) : ℝ) / SR) - (3 / 4 : ℝ) * ((u : ℝ) / SR) ≤
        ((negPHiZ k : ℤ) : ℝ) / SR := by
      unfold negPHiZ
      have := div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ SR)
      refine le_trans ?_ this
      push_cast
      exact le_of_eq (by ring)
    have hmul : Real.pi / 4 * Real.exp ((u : ℝ) / SR) ≤
        ((piHiZ : ℝ) / SR) / 4 * (((expPosHiZ u : ℤ) : ℝ) / SR) := by
      exact mul_le_mul (by linarith [pi_le_piHiZ]) hexp (Real.exp_pos _).le (by unfold piHiZ; positivity)
    linarith
  have hbounds := cert_negPHiZ_bounds hk
  have h3 : ((hLoZ k : ℤ) : ℝ) / SR ≤ Real.exp (-((negPHiZ k : ℤ) : ℝ) / SR) := by
    rw [show -((negPHiZ k : ℤ) : ℝ) / SR = -(((negPHiZ k : ℤ) : ℝ) / SR) by ring]
    exact expNegLoZ_le_exp_neg hbounds.1 hbounds.2
  linarith

lemma hKern_finite_bound :
    2 * ∫ u in (0 : ℝ)..(5 * Real.pi / 7), hKern u * Real.cos ((7 / 2 : ℝ) * u) < -(2 / 1000 : ℝ) := by
  set δ : ℝ := Real.pi / 56
  have hcont : Continuous (fun u : ℝ => hKern u * Real.cos ((7 / 2 : ℝ) * u)) :=
    (Real.continuous_exp.comp (by fun_prop)).mul (Real.continuous_cos.comp (by fun_prop))
  have hsplit : (∫ u in (0 : ℝ)..(5 * Real.pi / 7), hKern u * Real.cos ((7 / 2 : ℝ) * u)) =
      ∑ j ∈ Finset.range 40, ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ),
        hKern u * Real.cos ((7 / 2 : ℝ) * u) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 40)
      (a := fun j : ℕ => (j : ℝ) * δ)
      (f := fun u => hKern u * Real.cos ((7 / 2 : ℝ) * u))
      (fun _ _ => hcont.intervalIntegrable _ _)
    have h0 : ((0 : ℕ) : ℝ) * δ = 0 := by simp
    have h40 : ((40 : ℕ) : ℝ) * δ = 5 * Real.pi / 7 := by simp only [δ]; push_cast; ring
    rw [h0, h40] at h
    exact h.symm
  rw [hsplit]
  have hcos_int : ∀ j : ℕ,
      (∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), Real.cos ((7 / 2 : ℝ) * u)) =
        (2 / 7 : ℝ) * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16)) := by
    intro j
    have hd : ∀ u ∈ uIcc ((j : ℝ) * δ) (((j + 1 : ℕ) : ℝ) * δ),
        HasDerivAt (fun x : ℝ => (2 / 7 : ℝ) * Real.sin ((7 / 2 : ℝ) * x)) (Real.cos ((7 / 2 : ℝ) * u)) u := by
      intro u _
      have h1 := (Real.hasDerivAt_sin ((7 / 2 : ℝ) * u)).comp u ((hasDerivAt_id u).const_mul (7 / 2 : ℝ))
      refine (h1.const_mul (2 / 7 : ℝ)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _)]
    have he1 : (7 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ) * δ) = ((j + 1 : ℕ) : ℝ) * Real.pi / 16 := by
      simp only [δ]; ring
    have he0 : (7 / 2 : ℝ) * ((j : ℝ) * δ) = (j : ℝ) * Real.pi / 16 := by
      simp only [δ]; ring
    rw [he1, he0]; ring
  have hslice : ∀ j ∈ Finset.range 40,
      (∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern u * Real.cos ((7 / 2 : ℝ) * u)) ≤
        (2 / 7 : ℝ) * (((sliceUpperZ j : ℤ) : ℝ) / (SR * SR)) := by
    intro j hj
    have hj40 : j < 40 := Finset.mem_range.mp hj
    have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by
      have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [show 0 < δ by positivity]
    have hds_le : Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16) ≤
        ((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR := by
      rw [Int.cast_sub, sub_div]
      linarith [sin_le_sinKHiZ (j + 1), sinKLoZ_le_sin j]
    unfold sliceUpperZ
    dsimp only
    split_ifs with hpos_case
    · have hcos_nonneg : ∀ u ∈ Icc ((j : ℝ) * δ) (((j + 1 : ℕ) : ℝ) * δ), 0 ≤ Real.cos ((7 / 2 : ℝ) * u) := by
        intro u ⟨hu1, hu2⟩
        rcases hpos_case with hj8 | hj24
        · have ha : 0 ≤ (7 / 2 : ℝ) * u := by
            have : 0 ≤ (j : ℝ) * δ := by positivity
            linarith
          have hb : (7 / 2 : ℝ) * u ≤ Real.pi / 2 := by
            have hj8r : ((j + 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : j + 1 ≤ 8)
            have : (7 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ) * δ) ≤ Real.pi / 2 := by
              simp only [δ]; nlinarith [Real.pi_pos]
            linarith
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb⟩
        · have ha : 3 * Real.pi / 2 ≤ (7 / 2 : ℝ) * u := by
            have hj24r : (24 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj24
            have : 3 * Real.pi / 2 ≤ (7 / 2 : ℝ) * ((j : ℝ) * δ) := by
              simp only [δ]; nlinarith [Real.pi_pos]
            linarith
          have hb : (7 / 2 : ℝ) * u ≤ 5 * Real.pi / 2 := by
            have hj40r : ((j + 1 : ℕ) : ℝ) ≤ 40 := by exact_mod_cast (by omega : j + 1 ≤ 40)
            have : (7 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ) * δ) ≤ 5 * Real.pi / 2 := by
              simp only [δ]; nlinarith [Real.pi_pos]
            linarith
          rw [show (7 / 2 : ℝ) * u = ((7 / 2 : ℝ) * u - 2 * Real.pi) + 2 * Real.pi by ring,
            Real.cos_add_two_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have h1 : (∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern u * Real.cos ((7 / 2 : ℝ) * u)) ≤
          ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern ((j : ℝ) * δ) * Real.cos ((7 / 2 : ℝ) * u) := by
        refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _) fun u hu => ?_
        have hjδ0 : 0 ≤ (j : ℝ) * δ := by positivity
        exact mul_le_mul_of_nonneg_right
          (hKern_antitoneOn (mem_Ici.mpr hjδ0) (mem_Ici.mpr (le_trans hjδ0 hu.1)) hu.1)
          (hcos_nonneg u hu)
      rw [intervalIntegral.integral_const_mul, hcos_int j] at h1
      have hds_nonneg : 0 ≤ Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16) := by
        have hint_nn : 0 ≤ ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), Real.cos ((7 / 2 : ℝ) * u) :=
          intervalIntegral.integral_nonneg hle hcos_nonneg
        rw [hcos_int j] at hint_nn
        linarith
      have hh : hKern ((j : ℝ) * δ) ≤ ((hHiZ j : ℤ) : ℝ) / SR := by
        rw [show (j : ℝ) * δ = (j : ℝ) * Real.pi / 56 by simp only [δ]; ring]
        exact hKern_le_hHiZ (by omega)
      have hh_hi0 : (0 : ℝ) ≤ ((hHiZ j : ℤ) : ℝ) / SR := le_trans (hKern_pos _).le hh
      have hmul_eq : (((hHiZ j * (sinKHiZ (j + 1) - sinKLoZ j) : ℤ) : ℝ) / (SR * SR)) =
          (((hHiZ j : ℤ) : ℝ) / SR) * (((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR) := by
        push_cast; ring
      rw [hmul_eq]
      calc ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern u * Real.cos ((7 / 2 : ℝ) * u)
          ≤ hKern ((j : ℝ) * δ) * ((2 / 7 : ℝ) * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16))) := h1
        _ = (2 / 7 : ℝ) * (hKern ((j : ℝ) * δ) * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16))) := by ring
        _ ≤ (2 / 7 : ℝ) * ((((hHiZ j : ℤ) : ℝ) / SR) * (((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul hh hds_le hds_nonneg hh_hi0
    · have hj8 : 8 ≤ j := by omega
      have hj24 : j < 24 := by omega
      have hcos_nonpos : ∀ u ∈ Icc ((j : ℝ) * δ) (((j + 1 : ℕ) : ℝ) * δ), Real.cos ((7 / 2 : ℝ) * u) ≤ 0 := by
        intro u ⟨hu1, hu2⟩
        have ha : Real.pi / 2 ≤ (7 / 2 : ℝ) * u := by
          have hj8r : (8 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj8
          have : Real.pi / 2 ≤ (7 / 2 : ℝ) * ((j : ℝ) * δ) := by
            simp only [δ]; nlinarith [Real.pi_pos]
          linarith
        have hb : (7 / 2 : ℝ) * u ≤ 3 * Real.pi / 2 := by
          have hj24r : ((j + 1 : ℕ) : ℝ) ≤ 24 := by exact_mod_cast (by omega : j + 1 ≤ 24)
          have : (7 / 2 : ℝ) * (((j + 1 : ℕ) : ℝ) * δ) ≤ 3 * Real.pi / 2 := by
            simp only [δ]; nlinarith [Real.pi_pos]
          linarith
        rw [show (7 / 2 : ℝ) * u = ((7 / 2 : ℝ) * u - Real.pi) + Real.pi by ring, Real.cos_add_pi]
        linarith [Real.cos_nonneg_of_mem_Icc (x := (7 / 2 : ℝ) * u - Real.pi) ⟨by linarith, by linarith⟩]
      have h1 : (∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern u * Real.cos ((7 / 2 : ℝ) * u)) ≤
          ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern (((j + 1 : ℕ) : ℝ) * δ) * Real.cos ((7 / 2 : ℝ) * u) := by
        refine intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _) fun u hu => ?_
        have hjδ0 : 0 ≤ (j : ℝ) * δ := by positivity
        have hanti : hKern (((j + 1 : ℕ) : ℝ) * δ) ≤ hKern u :=
          hKern_antitoneOn (mem_Ici.mpr (le_trans hjδ0 hu.1)) (mem_Ici.mpr (by positivity)) hu.2
        exact mul_le_mul_of_nonpos_right hanti (hcos_nonpos u hu)
      rw [intervalIntegral.integral_const_mul, hcos_int j] at h1
      have hds_hi_np : (((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR) ≤ 0 := by
        have h := cert_dsHiZ_neg hj40 hpos_case
        have hr : ((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      have hh : ((hLoZ (j + 1) : ℤ) : ℝ) / SR ≤ hKern (((j + 1 : ℕ) : ℝ) * δ) := by
        rw [show ((j + 1 : ℕ) : ℝ) * δ = ((j + 1 : ℕ) : ℝ) * Real.pi / 56 by simp only [δ]; ring]
        exact hLoZ_le_hKern (k := j + 1) (by omega)
      have hmul_eq : (((hLoZ (j + 1) * (sinKHiZ (j + 1) - sinKLoZ j) : ℤ) : ℝ) / (SR * SR)) =
          (((hLoZ (j + 1) : ℤ) : ℝ) / SR) * (((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR) := by
        push_cast; ring
      rw [hmul_eq]
      calc ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ), hKern u * Real.cos ((7 / 2 : ℝ) * u)
          ≤ hKern (((j + 1 : ℕ) : ℝ) * δ) * ((2 / 7 : ℝ) * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16))) := h1
        _ = (2 / 7 : ℝ) * (hKern (((j + 1 : ℕ) : ℝ) * δ) * (Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / 16) - Real.sin ((j : ℝ) * Real.pi / 16))) := by ring
        _ ≤ (2 / 7 : ℝ) * (hKern (((j + 1 : ℕ) : ℝ) * δ) * (((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hds_le (hKern_pos _).le
        _ ≤ (2 / 7 : ℝ) * ((((hLoZ (j + 1) : ℤ) : ℝ) / SR) * (((sinKHiZ (j + 1) - sinKLoZ j : ℤ) : ℝ) / SR)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonpos_right hh hds_hi_np
  have hsum_le : (∑ j ∈ Finset.range 40, ∫ u in ((j : ℝ) * δ)..(((j + 1 : ℕ) : ℝ) * δ),
      hKern u * Real.cos ((7 / 2 : ℝ) * u)) ≤
      (2 / 7 : ℝ) * ∑ j ∈ Finset.range 40, (((sliceUpperZ j : ℤ) : ℝ) / (SR * SR)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hslice
  have hsum_eq : (∑ j ∈ Finset.range 40, (((sliceUpperZ j : ℤ) : ℝ) / (SR * SR))) =
      (-83722317 : ℝ) / (SR * SR) := by
    rw [← Finset.sum_div, ← Int.cast_sum, ← blockSumZ_eq_finset_sum 40, cert_sumZ_eq]
    norm_num
  rw [hsum_eq] at hsum_le
  have h47 : 2 * ((2 / 7 : ℝ) * ((-83722317 : ℝ) / (SR * SR))) < -(2 / 1000 : ℝ) := by
    norm_num
  linarith

lemma LambdaReal_seven_neg : LambdaReal 7 < 0 := by
  unfold LambdaReal
  let fMain : ℝ → ℝ := fun v => 2 * Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v)
  let fRem : ℝ → ℝ := fun v =>
    (HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) - 2 * Real.exp (-Real.pi * v / 4)) *
      v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v)
  have hint_main : IntegrableOn fMain (Ioi (1 : ℝ)) volume := by
    have h := (integrableOn_comp_exp_Ioi (fun v =>
      Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v)) 0).mp
      ((integrableOn_hKern_cos 0).congr_fun (fun u _ => by
        simp only [smul_eq_mul, Real.log_exp, hKern]
        rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← mul_assoc, ← mul_assoc,
          mul_comm (Real.exp u), mul_assoc (Real.exp (-Real.pi * Real.exp u / 4)),
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring) measurableSet_Ioi)
    rw [Real.exp_zero] at h
    have h2 : IntegrableOn (fun v => 2 * (Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) *
        Real.cos ((7 / 2 : ℝ) * Real.log v))) (Ioi (1 : ℝ)) volume := h.const_mul 2
    exact h2.congr_fun (fun v _ => by simp only [fMain]; ring) measurableSet_Ioi
  have hint_tot := integrableOn_sinKernel_quarter_Ioi 7
  have hint_rem : IntegrableOn fRem (Ioi (1 : ℝ)) volume := by
    refine (hint_tot.sub hint_main).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [fRem, fMain, Pi.sub_apply]; ring
  have hdecomp : (∫ v in Ioi (1 : ℝ), HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) *
      v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v)) =
      (∫ v in Ioi (1 : ℝ), fMain v) + (∫ v in Ioi (1 : ℝ), fRem v) := by
    rw [← integral_add hint_main hint_rem]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [fMain, fRem]; ring
  rw [hdecomp]
  have hrem_lt : ∫ v in Ioi (1 : ℝ), fRem v < 1 / 1000 := by
    have hdom_int : IntegrableOn (fun v : ℝ => 7 * Real.exp (-(9 * Real.pi / 4) * v)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(9 * Real.pi / 4) < 0) 1).const_mul 7
    have hle : ∫ v in Ioi (1 : ℝ), fRem v ≤ ∫ v in Ioi (1 : ℝ), 7 * Real.exp (-(9 * Real.pi / 4) * v) := by
      refine setIntegral_mono_on hint_rem hdom_int measurableSet_Ioi fun v hv => ?_
      have hv1 : 1 ≤ v := le_of_lt hv
      have hv0 : 0 < v := lt_trans zero_lt_one hv
      have hrb := sinKernel_quarter_rem_bound hv1
      have hpow : v ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hv1 (by norm_num)
      have hcos : |Real.cos ((7 / 2 : ℝ) * Real.log v)| ≤ 1 := Real.abs_cos_le_one _
      have habs : |fRem v| ≤ 7 * Real.exp (-(9 * Real.pi / 4) * v) := by
        simp only [fRem, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
        have heq : -9 * Real.pi * v / 4 = -(9 * Real.pi / 4) * v := by ring
        rw [← heq]
        calc |HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) - 2 * Real.exp (-Real.pi * v / 4)| *
              v ^ (-(1 / 4 : ℝ)) * |Real.cos ((7 / 2 : ℝ) * Real.log v)|
            ≤ |HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) - 2 * Real.exp (-Real.pi * v / 4)| *
              v ^ (-(1 / 4 : ℝ)) := mul_le_of_le_one_right (by positivity) hcos
          _ ≤ |HurwitzZeta.sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (v / 4) - 2 * Real.exp (-Real.pi * v / 4)| :=
              mul_le_of_le_one_right (abs_nonneg _) hpow
          _ ≤ 7 * Real.exp (-9 * Real.pi * v / 4) := hrb
      exact le_trans (le_abs_self _) habs
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [Real.pi_pos] : -(9 * Real.pi / 4) < 0) 1] at hle
    have hval : 7 * (-Real.exp (-(9 * Real.pi / 4) * 1) / -(9 * Real.pi / 4)) < 1 / 1000 := by
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have h9pi : (7 : ℝ) < 9 * Real.pi / 4 := by linarith
      have hexp : Real.exp (-(9 * Real.pi / 4)) < 1 / 1000 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
        exact lt_trans exp_seven_gt_thousand (Real.exp_lt_exp.mpr h9pi)
      have hcoef : 7 / (9 * Real.pi / 4) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have heq : 7 * (-Real.exp (-(9 * Real.pi / 4) * 1) / -(9 * Real.pi / 4)) =
          (7 / (9 * Real.pi / 4)) * Real.exp (-(9 * Real.pi / 4)) := by
        rw [mul_one]; ring
      rw [heq]
      nlinarith [Real.exp_pos (-(9 * Real.pi / 4))]
    linarith
  have hmain_lt : ∫ v in Ioi (1 : ℝ), fMain v < -(2 / 1000 : ℝ) := by
    have hchg : (∫ v in Ioi (1 : ℝ), fMain v) =
        2 * ∫ u in Ioi (0 : ℝ), hKern u * Real.cos ((7 / 2 : ℝ) * u) := by
      have h1 := integral_comp_exp_Ioi (fun v : ℝ =>
        Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v)) 0
      rw [Real.exp_zero] at h1
      have h2 : (∫ v in Ioi (1 : ℝ), fMain v) =
          2 * ∫ v in Ioi (1 : ℝ), Real.exp (-Real.pi * v / 4) * v ^ (-(1 / 4 : ℝ)) * Real.cos ((7 / 2 : ℝ) * Real.log v) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => by simp only [fMain]; ring
      rw [h2, ← h1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [smul_eq_mul, Real.log_exp, hKern]
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← mul_assoc, ← mul_assoc,
        mul_comm (Real.exp u), mul_assoc (Real.exp (-Real.pi * Real.exp u / 4)),
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [hchg]
    have hsplit : (Ioi (0 : ℝ) : Set ℝ) = Ioc (0 : ℝ) (5 * Real.pi / 7) ∪ Ioi (5 * Real.pi / 7) :=
      (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
    have hint0 := integrableOn_hKern_cos 0
    rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Ioc_subset_Ioi_self)
      (hint0.mono_set (Ioi_subset_Ioi (by positivity))),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 5 * Real.pi / 7)]
    linarith [hKern_finite_bound, hKern_tail_nonpos]
  linarith

/-- **Part 1 Main Theorem**: `L(s, χ₄) = HurwitzZeta.sinZeta (1/4) s` has a zero `1/2 + γ*I` with `0 < γ < 7`. -/
theorem exists_zero_sinZeta_quarter :
    ∃ γ ∈ Ioo (0 : ℝ) 7,
      HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 2 : ℂ) + (γ : ℂ) * I) = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (LambdaReal 7) (LambdaReal 0) :=
    ⟨LambdaReal_seven_neg.le, LambdaReal_zero_pos.le⟩
  have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := 7) (by norm_num)
    continuous_LambdaReal.continuousOn hmem
  rcases hivt with ⟨γ, hγ_icc, hγ_zero⟩
  have hγ0 : 0 < γ := by
    rcases eq_or_lt_of_le hγ_icc.1 with rfl | h
    · linarith [LambdaReal_zero_pos]
    · exact h
  have hγ7 : γ < 7 := by
    rcases eq_or_lt_of_le hγ_icc.2 with rfl | h
    · linarith [LambdaReal_seven_neg]
    · exact h
  refine ⟨γ, ⟨hγ0, hγ7⟩, ?_⟩
  have hcrit := completedSinZeta_quarter_critLine γ
  rw [hγ_zero, Complex.ofReal_zero] at hcrit
  have h4ne : (4 : ℂ) ^ (((1 / 2 : ℂ) + (γ : ℂ) * I + 1) / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hcomp0 : HurwitzZeta.completedSinZeta ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 2 : ℂ) + (γ : ℂ) * I) = 0 :=
    (mul_eq_zero.mp hcrit).resolve_left h4ne
  rw [HurwitzZeta.sinZeta, hcomp0, zero_div]

end DisproveT51Part1
end Part1

section Part2
open Complex Real MeasureTheory Set Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius LSeries.notation

namespace DisproveT51Part2

def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

noncomputable def eta0 (t : ℝ) : ℝ :=
  if 0 < t then 4 * max 0 (Real.log 2 - |Real.log (2 * t)|) else 0

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb : b % 4 < 4 := Nat.mod_lt b (by omega)
  have hab4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have hab2 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by omega
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  rw [hab4, hab2, ha2, hb2]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

lemma chi4_zero : chi4 0 = 0 := by unfold chi4; simp
lemma chi4_one : chi4 1 = 1 := by unfold chi4; simp
lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

lemma sin_half_pi_nat (n : ℕ) : Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) = chi4 n := by
  have h1 : 2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ) = (n : ℝ) * (Real.pi / 2) := by ring
  rw [h1]
  have hmod : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : (n : ℝ) * (Real.pi / 2) = (n % 4 : ℕ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    have : (n : ℝ) = 4 * (n / 4 : ℕ) + (n % 4 : ℕ) := by exact_mod_cast hmod
    rw [this]; ring
  rw [hr, Real.sin_add_nat_mul_two_pi]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  have h2 : n % 2 = (n % 4) % 2 := by omega
  unfold chi4
  rw [h2]
  interval_cases (n % 4)
  · simp
  · simp
  · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · simp [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]

lemma eta0_nonneg (t : ℝ) : 0 ≤ eta0 t := by
  unfold eta0; split_ifs
  · positivity
  · rfl

lemma eta0_le (t : ℝ) : eta0 t ≤ 4 * Real.log 2 := by
  unfold eta0; split_ifs
  · have : max 0 (Real.log 2 - |Real.log (2 * t)|) ≤ Real.log 2 := by
      apply max_le (Real.log_nonneg (by norm_num))
      linarith [abs_nonneg (Real.log (2 * t))]
    linarith
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))

lemma eta0_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : eta0 t = 0 := by
  unfold eta0; split_ifs with h0
  · have h2t : 2 * t ≤ 1 / 2 := by linarith
    have hlog : Real.log (2 * t) ≤ -Real.log 2 := by
      rw [← Real.log_inv]; exact Real.log_le_log (by positivity) (by linarith)
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
      rw [abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]; linarith
    have hmax : max 0 (Real.log 2 - |Real.log (2 * t)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · rfl

lemma eta0_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : eta0 t = 0 := by
  unfold eta0; split_ifs with h0
  · have hlog : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by positivity) (by linarith)
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := le_trans hlog (le_abs_self _)
    have hmax : max 0 (Real.log 2 - |Real.log (2 * t)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · rfl

lemma eta0_on_left {t : ℝ} (h1 : 1 / 4 < t) (h2 : t ≤ 1 / 2) :
    eta0 t = 4 * Real.log (4 * t) := by
  unfold eta0
  rw [if_pos (by linarith)]
  have h2t_le : 2 * t ≤ 1 := by linarith
  have hlog_le : Real.log (2 * t) ≤ 0 := Real.log_nonpos (by positivity) h2t_le
  rw [abs_of_nonpos hlog_le, sub_neg_eq_add, ← Real.log_mul (by norm_num) (by positivity)]
  have h4t : 2 * (2 * t) = 4 * t := by ring
  rw [h4t, max_eq_right (Real.log_nonneg (by linarith))]

lemma eta0_on_right {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t < 1) :
    eta0 t = -4 * Real.log t := by
  unfold eta0
  rw [if_pos (by linarith)]
  have hlog_ge : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlog_ge, Real.log_mul (by norm_num) (by linarith)]
  have hsub : Real.log 2 - (Real.log 2 + Real.log t) = -Real.log t := by ring
  rw [hsub, max_eq_right (by linarith [Real.log_nonpos (by linarith : (0 : ℝ) ≤ t) h2.le])]
  ring

lemma continuous_eta0 : Continuous eta0 := by
  have h1 : ContinuousOn eta0 (Ioi 0) := by
    refine ContinuousOn.congr (f := fun t => 4 * max 0 (Real.log 2 - |Real.log (2 * t)|)) ?_ ?_
    · intro t ht
      have ht0 : 0 < t := ht
      have hne : (2 * t : ℝ) ≠ 0 := by positivity
      exact (continuousAt_const.mul (continuousAt_const.max (continuousAt_const.sub
        ((Real.continuousAt_log hne).comp (continuousAt_const.mul continuousAt_id)).abs))).continuousWithinAt
    · intro t ht; simp [eta0, mem_Ioi.mp ht]
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_or_ge 0 t with ht | ht
  · exact h1.continuousAt (isOpen_Ioi.mem_nhds ht)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds (by linarith : t < 1 / 4)] with y hy
    exact (eta0_eq_zero_of_le_quarter hy.le).symm

/-- Exact Mellin transform of `eta0` on `(1/4, 1)` for `s ≠ 0`. -/
lemma mellin_eta0_exact {s : ℂ} (hs : s ≠ 0) :
    (∫ t in (1 / 4 : ℝ)..1, (eta0 t : ℂ) * (t : ℂ) ^ (s - 1)) =
      4 * ((1 - (2 : ℂ) ^ (-s)) / s) ^ 2 := by
  have hcont : ContinuousOn (fun t : ℝ => (eta0 t : ℂ) * (t : ℂ) ^ (s - 1)) (uIcc (1 / 4 : ℝ) 1) := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    refine (Complex.continuous_ofReal.comp continuous_eta0).continuousAt.mul ?_ |>.continuousWithinAt
    exact (continuousAt_cpow_const (Or.inl (by exact_mod_cast ht0))).comp
      Complex.continuous_ofReal.continuousAt
  have hint1 : IntervalIntegrable (fun t : ℝ => (eta0 t : ℂ) * (t : ℂ) ^ (s - 1)) volume (1 / 4) (1 / 2) :=
    (hcont.mono (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => (eta0 t : ℂ) * (t : ℂ) ^ (s - 1)) volume (1 / 2) 1 :=
    (hcont.mono (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), (eta0 t : ℂ) * (t : ℂ) ^ (s - 1)) =
      4 * (((1 / 2 : ℂ) ^ s * (Real.log 2 : ℂ) / s) - ((1 / 2 : ℂ) ^ s - (1 / 4 : ℂ) ^ s) / s ^ 2) := by
    have heq : EqOn (fun t : ℝ => (eta0 t : ℂ) * (t : ℂ) ^ (s - 1))
        (fun t : ℝ => 4 * (Real.log (4 * t) : ℂ) * (t : ℂ) ^ (s - 1)) (Ioc (1 / 4 : ℝ) (1 / 2 : ℝ)) := by
      intro t ⟨h1, h2⟩
      dsimp only
      rw [eta0_on_left h1 h2]; push_cast; ring
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
      setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    let F : ℝ → ℂ := fun t => 4 * ((t : ℂ) ^ s * (Real.log (4 * t) : ℂ) / s - (t : ℂ) ^ s / s ^ 2)
    have hderiv : ∀ t ∈ uIcc (1 / 4 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (4 * (Real.log (4 * t) : ℂ) * (t : ℂ) ^ (s - 1)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hts : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t :=
        hasDerivAt_ofReal_cpow_const ht0.ne' hs
      have hlog : HasDerivAt (fun x : ℝ => (Real.log (4 * x) : ℂ)) ((t : ℂ)⁻¹) t := by
        have h1 : HasDerivAt (fun x : ℝ => Real.log (4 * x)) (1 / t) t := by
          have h4 := (hasDerivAt_id t).const_mul (4 : ℝ)
          have hcomp := (Real.hasDerivAt_log (by positivity : (4 * t : ℝ) ≠ 0)).comp t h4
          refine hcomp.congr_deriv ?_
          field_simp [ht0.ne']
        simpa [one_div] using h1.ofReal_comp
      have hprod := hts.mul hlog
      have hF : HasDerivAt F (4 * (((s * (t : ℂ) ^ (s - 1) * (Real.log (4 * t) : ℂ) + (t : ℂ) ^ s * (t : ℂ)⁻¹) / s) -
          (s * (t : ℂ) ^ (s - 1)) / s ^ 2)) t :=
        ((hprod.div_const s).sub (hts.div_const (s ^ 2))).const_mul 4
      refine hF.congr_deriv ?_
      have hpow : (t : ℂ) ^ s * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1) := by
        rw [Complex.cpow_sub _ _ (by exact_mod_cast ht0.ne'), Complex.cpow_one, div_eq_mul_inv]
      rw [hpow]
      field_simp [hs]
      ring
    have hintF : IntervalIntegrable (fun t : ℝ => 4 * (Real.log (4 * t) : ℂ) * (t : ℂ) ^ (s - 1)) volume (1 / 4) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have h1 : ContinuousAt (fun x : ℝ => (Real.log (4 * x) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log (by positivity)).comp (continuousAt_const.mul continuousAt_id))
      have h2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) t :=
        (continuousAt_cpow_const (Or.inl (by exact_mod_cast ht0))).comp Complex.continuous_ofReal.continuousAt
      exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF]
    simp only [F]
    norm_num
    ring
  have hright : (∫ t in (1 / 2 : ℝ)..1, (eta0 t : ℂ) * (t : ℂ) ^ (s - 1)) =
      4 * (-((1 / 2 : ℂ) ^ s * (Real.log 2 : ℂ) / s) + (1 - (1 / 2 : ℂ) ^ s) / s ^ 2) := by
    have heq : EqOn (fun t : ℝ => (eta0 t : ℂ) * (t : ℂ) ^ (s - 1))
        (fun t : ℝ => -4 * (Real.log t : ℂ) * (t : ℂ) ^ (s - 1)) (Ioo (1 / 2 : ℝ) 1) := by
      intro t ⟨h1, h2⟩
      dsimp only
      rw [eta0_on_right h1.le h2]; push_cast; ring
    have heq_ae : ∀ᵐ t ∂volume, t ∈ Ioc (1 / 2 : ℝ) 1 →
        (eta0 t : ℂ) * (t : ℂ) ^ (s - 1) = -4 * (Real.log t : ℂ) * (t : ℂ) ^ (s - 1) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ⟨h1, h2⟩
      exact heq ⟨h1, lt_of_le_of_ne h2 ht1⟩
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_congr_ae measurableSet_Ioc heq_ae,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    let G : ℝ → ℂ := fun t => 4 * (-(t : ℂ) ^ s * (Real.log t : ℂ) / s + (t : ℂ) ^ s / s ^ 2)
    have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt G (-4 * (Real.log t : ℂ) * (t : ℂ) ^ (s - 1)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hts : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t :=
        hasDerivAt_ofReal_cpow_const ht0.ne' hs
      have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t : ℂ)⁻¹) t := by
        simpa using (Real.hasDerivAt_log ht0.ne').ofReal_comp
      have hprod := hts.neg.mul hlog
      have hG : HasDerivAt G (4 * (((-(s * (t : ℂ) ^ (s - 1)) * (Real.log t : ℂ) + -(t : ℂ) ^ s * (t : ℂ)⁻¹) / s) +
          (s * (t : ℂ) ^ (s - 1)) / s ^ 2)) t :=
        ((hprod.div_const s).add (hts.div_const (s ^ 2))).const_mul 4
      refine hG.congr_deriv ?_
      have hpow : (t : ℂ) ^ s * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1) := by
        rw [Complex.cpow_sub _ _ (by exact_mod_cast ht0.ne'), Complex.cpow_one, div_eq_mul_inv]
      have hpow' : -(t : ℂ) ^ s * (t : ℂ)⁻¹ = -(t : ℂ) ^ (s - 1) := by
        rw [neg_mul, hpow]
      rw [hpow']
      field_simp [hs]
      ring
    have hintG : IntervalIntegrable (fun t : ℝ => -4 * (Real.log t : ℂ) * (t : ℂ) ^ (s - 1)) volume (1 / 2) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have h1 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')
      have h2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) t :=
        (continuousAt_cpow_const (Or.inl (by exact_mod_cast ht0))).comp Complex.continuous_ofReal.continuousAt
      exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintG]
    simp only [G]
    have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [Complex.ofReal_one, Complex.one_cpow, Real.log_one, Complex.ofReal_zero]
    push_cast
    rw [hloghalf]
    push_cast
    ring
  rw [hleft, hright]
  have h2 : (1 / 2 : ℂ) ^ s = (2 : ℂ) ^ (-s) := by
    rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2⁻¹), Real.log_inv,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring_nf
  have h4 : (1 / 4 : ℂ) ^ s = ((2 : ℂ) ^ (-s)) ^ 2 := by
    rw [show (1 / 4 : ℂ) = (((2⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) by norm_num,
      Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ 2), Real.log_pow, Real.log_inv,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      ← Complex.exp_nat_mul]
    push_cast; ring_nf
  rw [h2, h4]
  ring

lemma mellin_eta0_full {s : ℂ} (hs : s ≠ 0) :
    mellin (fun t : ℝ => (eta0 t : ℂ)) s = 4 * ((1 - (2 : ℂ) ^ (-s)) / s) ^ 2 := by
  rw [mellin]
  have hind : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (eta0 t : ℂ))
      ((Ioc (1 / 4 : ℝ) 1).indicator (fun t : ℝ => (eta0 t : ℂ) * (t : ℂ) ^ (s - 1))) (Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    by_cases ht : t ∈ Ioc (1 / 4 : ℝ) 1
    · rw [indicator_of_mem ht, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem ht, smul_eq_mul]
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · rw [eta0_eq_zero_of_le_quarter hle, Complex.ofReal_zero, mul_zero]
      · rw [eta0_eq_zero_of_one_le hgt.le, Complex.ofReal_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))),
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  exact mellin_eta0_exact hs

/-! ### The smoothed Möbius-character sum `A(T)` and its Mellin transform `G(s)` -/

/-- Smoothed Möbius-character sum `A(T) = ∑' d, μ(d) * χ₄(d) * η₀(d / T)`. -/
noncomputable def A (T : ℝ) : ℝ :=
  ∑' d : ℕ, (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)

lemma A_eq_finset_sum {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : T ≤ N) :
    A T = ∑ d ∈ Finset.range N, (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T) := by
  unfold A
  refine tsum_eq_sum fun d hd => ?_
  have hdN : N ≤ d := by simpa [Finset.mem_range] using hd
  have hge : 1 ≤ (d : ℝ) / T := by
    rw [one_le_div hT]
    exact le_trans hN (by exact_mod_cast hdN)
  rw [eta0_eq_zero_of_one_le hge, mul_zero]

lemma A_eq_zero_of_le_one {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) : A T = 0 := by
  rw [A_eq_finset_sum hT0 (N := 1) (by exact_mod_cast hT1)]
  simp

lemma continuousOn_A : ContinuousOn A (Ioi (0 : ℝ)) := by
  intro T0 hT0
  have hT0' : 0 < T0 := hT0
  let N : ℕ := ⌊2 * T0⌋₊ + 1
  have hN : 2 * T0 < (N : ℝ) := by
    simp only [N]; push_cast; exact Nat.lt_floor_add_one (2 * T0)
  have hcont_sum : ContinuousOn (fun T : ℝ => ∑ d ∈ Finset.range N, (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)) (Ioi 0) := by
    refine continuousOn_finsetSum _ fun d _ => ?_
    intro T hT
    have hTpos : 0 < T := hT
    exact (continuousAt_const.mul (continuous_eta0.continuousAt.comp
      (continuousAt_const.div continuousAt_id hTpos.ne'))).continuousWithinAt
  have hnhds : Ioo (T0 / 2) (2 * T0) ∈ 𝓝 T0 := Ioo_mem_nhds (by linarith) (by linarith)
  have heq : A =ᶠ[𝓝 T0] fun T : ℝ => ∑ d ∈ Finset.range N, (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T) := by
    filter_upwards [hnhds] with T ⟨h1, h2⟩
    exact A_eq_finset_sum (by linarith) (le_trans h2.le hN.le)
  exact ((hcont_sum.continuousAt (isOpen_Ioi.mem_nhds hT0')).congr heq.symm).continuousWithinAt

lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num

lemma abs_A_le_global {M : ℝ} (hM : ∀ T : ℝ, 3000 ≤ T → |A T| ≤ M) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ T : ℝ, 0 < T → |A T| ≤ M0 := by
  refine ⟨max (max M 0) (3000 * (4 * Real.log 2)), le_trans (le_max_right M 0) (le_max_left _ _), ?_⟩
  intro T hT
  by_cases h3 : 3000 ≤ T
  · exact le_trans (hM T h3) (le_trans (le_max_left _ _) (le_max_left _ _))
  · have h3' : T < 3000 := lt_of_not_ge h3
    rw [A_eq_finset_sum hT (N := 3000) (by norm_num; linarith)]
    have htri : |∑ d ∈ Finset.range 3000, (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)| ≤
        ∑ d ∈ Finset.range 3000, |(μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ d ∈ Finset.range 3000, |(μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)| ≤ 4 * Real.log 2 := by
      intro d _
      rw [abs_mul, abs_mul, abs_of_nonneg (eta0_nonneg _)]
      have h1 : |(μ d : ℝ)| * |chi4 d| ≤ 1 := by
        calc |(μ d : ℝ)| * |chi4 d| ≤ 1 * 1 :=
              mul_le_mul (abs_moebius_le_one d) (abs_chi4_le_one d) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |(μ d : ℝ)| * |chi4 d| * eta0 ((d : ℝ) / T)
          ≤ 1 * eta0 ((d : ℝ) / T) := mul_le_mul_of_nonneg_right h1 (eta0_nonneg _)
        _ = eta0 ((d : ℝ) / T) := one_mul _
        _ ≤ 4 * Real.log 2 := eta0_le _
    have hsum : ∑ d ∈ Finset.range 3000, |(μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)| ≤
        ∑ _d ∈ Finset.range 3000, (4 * Real.log 2) := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    exact le_trans (le_trans htri hsum) (le_max_right _ _)

/-- Mellin transform `G(s) = ∫_{0}^∞ A(T) T^(-s-1) dT`. -/
noncomputable def G (s : ℂ) : ℂ :=
  mellin (fun T : ℝ => (A T : ℂ)) (-s)

lemma differentiableOn_G {M0 : ℝ} (hM0 : ∀ T : ℝ, 0 < T → |A T| ≤ M0) :
    DifferentiableOn ℂ G {s : ℂ | 0 < s.re} := by
  intro s hs
  have hsre : 0 < s.re := hs
  have hloc : LocallyIntegrableOn (fun T : ℝ => (A T : ℂ)) (Ioi (0 : ℝ)) volume :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_A).locallyIntegrableOn measurableSet_Ioi
  have htop : (fun T : ℝ => (A T : ℂ)) =O[atTop] (fun T : ℝ => T ^ (-(0 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨M0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [neg_zero, Real.rpow_zero, Real.norm_eq_abs, abs_one, mul_one, Complex.norm_real]
    exact hM0 T hT
  have hbot : (fun T : ℝ => (A T : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun T : ℝ => T ^ (-((-s).re - 1))) := by
    have hzero : (fun T : ℝ => (A T : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with T ⟨hT0, hT1⟩
      simp [A_eq_zero_of_le_one hT0 hT1.le]
    exact (Asymptotics.isBigO_zero _ _).congr' hzero.symm EventuallyEq.rfl
  have hdiff_mellin : DifferentiableAt ℂ (mellin (fun T : ℝ => (A T : ℂ))) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1) hloc
      htop (by simp [hsre]) hbot (by linarith)
  exact (hdiff_mellin.comp s (differentiableAt_id.neg)).differentiableWithinAt

lemma G_eq_LSeries_mul {s : ℂ} (hs : 1 < s.re) :
    G s = LSeries (fun n => ((μ n : ℝ) * chi4 n : ℂ)) s * (4 * ((1 - (2 : ℂ) ^ (-s)) / s) ^ 2) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; linarith
  unfold G mellin
  let F : ℕ → ℝ → ℂ := fun d T =>
    (T : ℂ) ^ (-s - 1) * (((μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T) : ℝ) : ℂ)
  have hF_int : ∀ d : ℕ, Integrable (F d) (volume.restrict (Ioi (0 : ℝ))) := by
    intro d
    by_cases hd : d = 0
    · subst hd
      have : F 0 = 0 := by ext T; simp [F]
      rw [this]; exact integrable_zero _ _ _
    · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hcont : ContinuousOn (F d) (Icc (d : ℝ) (4 * (d : ℝ))) := by
        intro T hT
        have hT0 : 0 < T := lt_of_lt_of_le hd0 hT.1
        have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s - 1)) T :=
          (continuousAt_cpow_const (Or.inl (by exact_mod_cast hT0))).comp Complex.continuous_ofReal.continuousAt
        have h2 : ContinuousAt (fun x : ℝ => (((μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / x) : ℝ) : ℂ)) T :=
          Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
            (continuous_eta0.continuousAt.comp (continuousAt_const.div continuousAt_id hT0.ne')))
        exact (h1.mul h2).continuousWithinAt
      have hind : EqOn (F d) ((Icc (d : ℝ) (4 * (d : ℝ))).indicator (F d)) (Ioi (0 : ℝ)) := by
        intro T hT
        have hT0 : 0 < T := hT
        by_cases hmem : T ∈ Icc (d : ℝ) (4 * (d : ℝ))
        · rw [indicator_of_mem hmem]
        · rw [indicator_of_notMem hmem]
          simp only [mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with hlt | hgt
          · have hge : 1 ≤ (d : ℝ) / T := by rw [one_le_div hT0]; exact hlt.le
            simp [F, eta0_eq_zero_of_one_le hge]
          · have hle : (d : ℝ) / T ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hT0 (by norm_num : (0 : ℝ) < 4)]; linarith
            simp [F, eta0_eq_zero_of_le_quarter hle]
      have hint_icc : IntegrableOn (F d) (Icc (d : ℝ) (4 * (d : ℝ))) volume :=
        hcont.integrableOn_Icc
      have hint_ind : IntegrableOn ((Icc (d : ℝ) (4 * (d : ℝ))).indicator (F d)) (Ioi (0 : ℝ)) volume := by
        have hinter_l : Icc (d : ℝ) (4 * (d : ℝ)) ∩ Ioi (0 : ℝ) = Icc (d : ℝ) (4 * (d : ℝ)) :=
          inter_eq_left.mpr (fun T hT => lt_of_lt_of_le hd0 hT.1)
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Icc, hinter_l]
        exact hint_icc
      exact hint_ind.congr_fun (fun T hT => (hind hT).symm) measurableSet_Ioi
  have hF_norm_le : ∀ d : ℕ, (∫ T in Ioi (0 : ℝ), ‖F d T‖) ≤ (12 * Real.log 2) * ((d : ℝ) ^ s.re)⁻¹ := by
    intro d
    by_cases hd : d = 0
    · subst hd
      have h0 : ∀ T : ℝ, ‖F 0 T‖ = 0 := fun T => by simp [F]
      simp_rw [h0, integral_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hdom : ∀ T ∈ Ioi (0 : ℝ),
          ‖F d T‖ ≤ (Icc (d : ℝ) (4 * (d : ℝ))).indicator (fun _ => (d : ℝ) ^ (-s.re - 1) * (4 * Real.log 2)) T := by
        intro T hT
        have hT0 : 0 < T := hT
        by_cases hmem : T ∈ Icc (d : ℝ) (4 * (d : ℝ))
        · rw [indicator_of_mem hmem]
          simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0]
          have hre : (-s - 1).re = -s.re - 1 := by simp
          rw [hre]
          have hrpow : T ^ (-s.re - 1) ≤ (d : ℝ) ^ (-s.re - 1) :=
            Real.rpow_le_rpow_of_nonpos hd0 hmem.1 (by linarith)
          have hcoef : |(μ d : ℝ)| * |chi4 d| * |eta0 ((d : ℝ) / T)| ≤ 4 * Real.log 2 := by
            rw [abs_of_nonneg (eta0_nonneg _)]
            have h1 : |(μ d : ℝ)| * |chi4 d| ≤ 1 := by
              calc |(μ d : ℝ)| * |chi4 d| ≤ 1 * 1 :=
                    mul_le_mul (abs_moebius_le_one d) (abs_chi4_le_one d) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact le_trans (mul_le_of_le_one_left (eta0_nonneg _) h1) (eta0_le _)
          exact mul_le_mul hrpow hcoef (by positivity) (Real.rpow_nonneg hd0.le _)
        · rw [indicator_of_notMem hmem]
          simp only [mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with hlt | hgt
          · have hge : 1 ≤ (d : ℝ) / T := by rw [one_le_div hT0]; exact hlt.le
            simp [F, eta0_eq_zero_of_one_le hge]
          · have hle : (d : ℝ) / T ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hT0 (by norm_num : (0 : ℝ) < 4)]; linarith
            simp [F, eta0_eq_zero_of_le_quarter hle]
      have hint_dom : IntegrableOn
          ((Icc (d : ℝ) (4 * (d : ℝ))).indicator (fun _ => (d : ℝ) ^ (-s.re - 1) * (4 * Real.log 2))) (Ioi (0 : ℝ)) volume := by
        have hinter_l : Icc (d : ℝ) (4 * (d : ℝ)) ∩ Ioi (0 : ℝ) = Icc (d : ℝ) (4 * (d : ℝ)) :=
          inter_eq_left.mpr (fun T hT => lt_of_lt_of_le hd0 hT.1)
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Icc, hinter_l]
        exact integrableOn_const (by simp [Real.volume_Icc])
      have hle := setIntegral_mono_on (hF_int d).norm hint_dom measurableSet_Ioi hdom
      have hinter : Ioi (0 : ℝ) ∩ Icc (d : ℝ) (4 * (d : ℝ)) = Icc (d : ℝ) (4 * (d : ℝ)) :=
        inter_eq_right.mpr (fun T hT => lt_of_lt_of_le hd0 hT.1)
      rw [setIntegral_indicator measurableSet_Icc, hinter,
        setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
      have hcalc : (4 * (d : ℝ) - (d : ℝ)) • ((d : ℝ) ^ (-s.re - 1) * (4 * Real.log 2)) =
          (12 * Real.log 2) * ((d : ℝ) ^ s.re)⁻¹ := by
        rw [smul_eq_mul, Real.rpow_sub hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp [hd0.ne']
        ring
      rw [hcalc] at hle
      exact hle
  have hF_sum : Summable (fun d : ℕ => ∫ T in Ioi (0 : ℝ), ‖F d T‖) := by
    refine Summable.of_nonneg_of_le (fun d => integral_nonneg fun _ => norm_nonneg _) hF_norm_le ?_
    exact (Real.summable_nat_rpow_inv.mpr hs).mul_left (12 * Real.log 2)
  have hfubini := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∫ T in Ioi (0 : ℝ), (T : ℂ) ^ (-s - 1) • (A T : ℂ)) =
      ∫ T in Ioi (0 : ℝ), ∑' d : ℕ, F d T := by
    refine setIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
    have hT0 : 0 < T := hT
    set N : ℕ := ⌊T⌋₊ + 1
    have hN : T ≤ (N : ℝ) := by
      simp only [N]; push_cast; exact (Nat.lt_floor_add_one T).le
    have hA := A_eq_finset_sum hT0 hN
    have hts : ∑' d : ℕ, F d T = ∑ d ∈ Finset.range N, F d T := by
      refine tsum_eq_sum fun d hd => ?_
      have hdN : N ≤ d := by simpa [Finset.mem_range] using hd
      have hge : 1 ≤ (d : ℝ) / T := by rw [one_le_div hT0]; exact le_trans hN (by exact_mod_cast hdN)
      simp [F, eta0_eq_zero_of_one_le hge]
    rw [hts, hA, smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum]
  rw [hlhs, ← hfubini]
  -- Evaluate each integral ∫ T in Ioi 0, F d T
  have hterm_eq : ∀ d : ℕ, (∫ T in Ioi (0 : ℝ), F d T) =
      LSeries.term (fun n => ((μ n : ℝ) * chi4 n : ℂ)) s d * (4 * ((1 - (2 : ℂ) ^ (-s)) / s) ^ 2) := by
    intro d
    by_cases hd : d = 0
    · subst hd
      have : F 0 = 0 := by ext T; simp [F]
      simp [this]
    · have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hpull : (∫ T in Ioi (0 : ℝ), F d T) =
          (((μ d : ℝ) * chi4 d : ℝ) : ℂ) * mellin (fun T : ℝ => (eta0 ((d : ℝ) / T) : ℂ)) (-s) := by
        rw [mellin, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun T _ => ?_
        simp only [F, smul_eq_mul, Complex.ofReal_mul]
        ring
      rw [hpull]
      have hinv : mellin (fun T : ℝ => (eta0 ((d : ℝ) / T) : ℂ)) (-s) =
          mellin (fun u : ℝ => (eta0 ((d : ℝ) * u) : ℂ)) s := by
        simpa [div_eq_mul_inv] using mellin_comp_inv (fun u : ℝ => (eta0 ((d : ℝ) * u) : ℂ)) (-s)
      rw [hinv, mellin_comp_mul_left (fun t : ℝ => (eta0 t : ℂ)) s hd0,
        mellin_eta0_full hs0, smul_eq_mul]
      rw [LSeries.term_of_ne_zero hd, Complex.cpow_neg, div_eq_mul_inv]
      push_cast; ring
  simp_rw [hterm_eq]
  rw [tsum_mul_right, LSeries]

lemma LSeries_moebius_chi4_mul_sinZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((μ n : ℝ) * chi4 n : ℂ)) s *
      HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s = 1 := by
  let a : ℕ → ℂ := fun n => ((μ n : ℝ) * chi4 n : ℂ)
  let b : ℕ → ℂ := fun n => (chi4 n : ℂ)
  have ha_sum : LSeriesSummable a s := by
    rw [LSeriesSummable]
    have hle : ∀ n : ℕ, ‖LSeries.term a s n‖ ≤ ((n : ℝ) ^ s.re)⁻¹ := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : s.re ≠ 0)]
      · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have h1 : ‖a n‖ ≤ 1 := by
          simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |(μ n : ℝ)| * |chi4 n| ≤ 1 * 1 :=
                mul_le_mul (abs_moebius_le_one n) (abs_chi4_le_one n) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h1
    exact Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr hs) hle
  have hb_has : LSeriesHasSum b s (HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s) := by
    have h := HurwitzZeta.LSeriesHasSum_sin (1 / 4 : ℝ) hs
    refine h.congr_fun fun n => ?_
    simp only [b, sin_half_pi_nat]
  have hconv := ha_sum.LSeriesHasSum.convolution hb_has
  have hconv_eq : a ⍟ b = LSeries.delta := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.convolution_map_zero, LSeries.delta]
    · rw [LSeries.convolution_def]
      simp only [a, b]
      have hfactor : ∑ x ∈ n.divisorsAntidiagonal,
          ((μ x.1 : ℝ) * chi4 x.1 : ℂ) * (chi4 x.2 : ℂ) =
          (chi4 n : ℂ) * ∑ d ∈ n.divisors, (μ d : ℂ) := by
        rw [Finset.mul_sum, ← Nat.sum_divisorsAntidiagonal (fun d _ => (chi4 n : ℂ) * (μ d : ℂ))]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [← hmul, chi4_mul]
        push_cast; ring
      rw [hfactor]
      have hmob : (∑ d ∈ n.divisors, (μ d : ℂ)) = if n = 1 then 1 else 0 := by
        have h1 : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℂ) =
            ((1 : ArithmeticFunction ℤ) n : ℂ) := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
        rw [ArithmeticFunction.mul_apply] at h1
        have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal, ((μ x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) : ℤ) =
            ∑ d ∈ n.divisors, (μ d : ℤ) := by
          rw [← Nat.sum_divisorsAntidiagonal (fun d _ => (μ d : ℤ))]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have h2 : x.2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hmul; exact hn hmul.symm
          simp [ArithmeticFunction.zeta_apply, h2]
        rw [hsum_eq] at h1
        simp only [Int.cast_sum, ArithmeticFunction.one_apply] at h1
        split_ifs at h1 ⊢ <;> simpa using h1
      rw [hmob, LSeries.delta]
      split_ifs with h1
      · subst h1; simp [chi4_one]
      · simp
  rw [hconv_eq] at hconv
  have hls := hconv.LSeries_eq
  rw [LSeries_delta] at hls
  exact hls.symm

/-- **Part 2 Main Theorem**: If `sinZeta (1/4)` has a zero `1/2 + γ*I` with `0 < γ < 7`,
then `A(T)` is unbounded on `[3000, ∞)`. -/
theorem unbounded_moebius_chi4_eta0
    (hzero : ∃ γ ∈ Ioo (0 : ℝ) 7,
      HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) ((1 / 2 : ℂ) + (γ : ℂ) * I) = 0) :
    ¬ ∃ M : ℝ, ∀ T : ℝ, 3000 ≤ T → |A T| ≤ M := by
  rintro ⟨M, hM⟩
  rcases abs_A_le_global hM with ⟨M0, _, hM0⟩
  rcases hzero with ⟨γ, _, hsin0⟩
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  let LHS : ℂ → ℂ := fun s => G s * HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s
  let RHS : ℂ → ℂ := fun s => 4 * ((1 - (2 : ℂ) ^ (-s)) / s) ^ 2
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := by
    have hconv : Convex ℝ U := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      by_cases ha0 : a = 0
      · subst ha0; nlinarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    exact hconv.isPreconnected
  have hLHS_an : AnalyticOnNhd ℂ LHS U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    exact (differentiableOn_G hM0).mul
      (HurwitzZeta.differentiableAt_sinZeta _).differentiableOn
  have hRHS_an : AnalyticOnNhd ℂ RHS U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro s hs
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp [U] at hs
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) s := by
      have : (fun z : ℂ => (2 : ℂ) ^ (-z)) = fun z : ℂ => Complex.exp (Complex.log (2 : ℂ) * (-z)) := by
        ext z; exact Complex.cpow_def_of_ne_zero (by norm_num) _
      rw [this]
      exact Complex.differentiableAt_exp.comp s (differentiableAt_const _ |>.mul differentiableAt_id.neg)
    have hdiv : DifferentiableAt ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (-z)) / z) s :=
      ((differentiableAt_const (1 : ℂ)).sub hpow).div differentiableAt_id hs0
    exact ((hdiv.pow 2).const_mul (4 : ℂ)).differentiableWithinAt
  have heq_right : ∀ s : ℂ, 1 < s.re → LHS s = RHS s := by
    intro s hs
    simp only [LHS, RHS]
    rw [G_eq_LSeries_mul hs, mul_comm (LSeries _ s), mul_assoc,
      LSeries_moebius_chi4_mul_sinZeta hs, mul_one]
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have hopen1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact heq_right s hs
  have hEqOn : EqOn LHS RHS U :=
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hU_preconn h2_mem hev
  set s0 : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * I
  have hs0_mem : s0 ∈ U := by simp [U, s0]
  have hval := hEqOn hs0_mem
  simp only [LHS, RHS, hsin0, mul_zero] at hval
  have hdiv0 : (1 - (2 : ℂ) ^ (-s0)) / s0 = 0 := by
    have hsq : ((1 - (2 : ℂ) ^ (-s0)) / s0) ^ 2 = 0 := by
      have : (4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hval.symm).resolve_left this
    exact sq_eq_zero_iff.mp hsq
  have hs0_ne : s0 ≠ 0 := by
    intro h; rw [h] at hs0_mem; simp [U] at hs0_mem
  have hpow1 : (2 : ℂ) ^ (-s0) = 1 := by
    have hsub : 1 - (2 : ℂ) ^ (-s0) = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hs0_ne
    exact (sub_eq_zero.mp hsub).symm
  have hnorm := congrArg norm hpow1
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm
  have hre : (-s0).re = -(1 / 2 : ℝ) := by simp [s0]
  rw [hre] at hnorm
  have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  linarith

end DisproveT51Part2
end Part2

section Part3
open Complex Real Set ArithmeticFunction TaoFivePrimes TaoFivePrimes.TypeIOuterDAssembly
open scoped BigOperators ArithmeticFunction.Moebius

namespace DisproveT51Part3

noncomputable def typeISlabS1 (x alpha : ℝ) (d : ℕ) : ℂ :=
  ∑ w ∈ fullInnerSupport x d,
    ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))

noncomputable def typeISlabS0 (x alpha : ℝ) (d : ℕ) : ℂ :=
  ∑ w ∈ fullInnerSupport x d, eta0VaughanTest x alpha (d * w)

noncomputable def typeISlabK (x alpha V : ℝ) (d : ℕ) : ℂ :=
  ∑ w ∈ transferredInnerSupport x V d,
    ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))

noncomputable def typeISlabS3 (x alpha U V : ℝ) : ℂ :=
  ∑ d ∈ (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d),
    ((μ d : ℂ) * (1 / 2 : ℂ)) * typeISlabK x alpha V d

/-! ### Character mod 4 and phase at `α = 1/4` -/

def chi4 (n : ℕ) : ℝ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma chi4_mul (a b : ℕ) : chi4 (a * b) = chi4 a * chi4 b := by
  unfold chi4
  have ha : a % 4 < 4 := Nat.mod_lt a (by omega)
  have hb : b % 4 < 4 := Nat.mod_lt b (by omega)
  have hab4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have hab2 : (a * b) % 2 = ((a % 4) * (b % 4)) % 2 := by omega
  have ha2 : a % 2 = (a % 4) % 2 := by omega
  have hb2 : b % 2 = (b % 4) % 2 := by omega
  rw [hab4, hab2, ha2, hb2]
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

lemma chi4_odd_two_mul_add_one (j : ℕ) : chi4 (2 * j + 1) = (-1 : ℝ) ^ j := by
  unfold chi4
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  rw [if_neg h1]
  by_cases hj : j % 2 = 0
  · have h4 : (2 * j + 1) % 4 = 1 := by omega
    rw [if_pos h4]
    have hev : Even j := Nat.even_iff.mpr hj
    exact (hev.neg_one_pow).symm
  · have h4 : (2 * j + 1) % 4 ≠ 1 := by omega
    rw [if_neg h4]
    have hodd : Odd j := Nat.odd_iff.mpr (by omega)
    exact (hodd.neg_one_pow).symm

lemma abs_chi4_le_one (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> norm_num

lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num

lemma coprime_two_iff_mod_two (n : ℕ) : n.Coprime 2 ↔ n % 2 = 1 := by
  rw [Nat.coprime_two_right, Nat.odd_iff]

lemma expCircle_quarter_odd {n : ℕ} (hn : n.Coprime 2) :
    expCircle ((1 / 4 : ℝ) * (n : ℝ)) = Complex.I * (chi4 n : ℂ) := by
  unfold expCircle
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((1 / 4 : ℝ) * (n : ℝ) : ℝ) : ℂ) =
      (((n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hmod : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : (n : ℝ) * (Real.pi / 2) = (n % 4 : ℕ) * (Real.pi / 2) + (n / 4 : ℕ) * (2 * Real.pi) := by
    have : (n : ℝ) = 4 * (n / 4 : ℕ) + (n % 4 : ℕ) := by exact_mod_cast hmod
    rw [this]; ring
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hr,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hodd : n % 2 = 1 := (coprime_two_iff_mod_two n).mp hn
  have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by omega
  unfold chi4
  rw [if_neg (by omega : n % 2 ≠ 0)]
  rcases hcases with h1 | h3
  · rw [h1, if_pos rfl]
    simp [mul_comm]
  · rw [h3, if_neg (by omega)]
    have h3pi : ((3 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by push_cast; ring
    rw [h3pi, Real.cos_add_pi, Real.sin_add_pi]
    simp [mul_comm]

/-! ### Basic `eta0` properties for `TaoFivePrimes.eta0` -/

lemma eta0_nonneg (t : ℝ) : 0 ≤ eta0 t := by
  unfold eta0; split_ifs
  · positivity
  · rfl

lemma eta0_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : eta0 t = 0 := by
  unfold eta0; split_ifs with h0
  · have h2t : 2 * t ≤ 1 / 2 := by linarith
    have hlog : Real.log (2 * t) ≤ -Real.log 2 := by
      rw [← Real.log_inv]; exact Real.log_le_log (by positivity) (by linarith)
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
      rw [abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]; linarith
    have hmax : max 0 (Real.log 2 - |Real.log (2 * t)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · rfl

lemma eta0_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : eta0 t = 0 := by
  unfold eta0; split_ifs with h0
  · have hlog : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by positivity) (by linarith)
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := le_trans hlog (le_abs_self _)
    have hmax : max 0 (Real.log 2 - |Real.log (2 * t)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · rfl

lemma eta0_on_left {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1 / 2) :
    eta0 t = 4 * Real.log (4 * t) := by
  unfold eta0
  rw [if_pos (by linarith)]
  have hlog_le : Real.log (2 * t) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  rw [abs_of_nonpos hlog_le, sub_neg_eq_add, ← Real.log_mul (by norm_num) (by positivity)]
  have h4t : 2 * (2 * t) = 4 * t := by ring
  rw [h4t, max_eq_right (Real.log_nonneg (by linarith))]

lemma eta0_on_right {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) :
    eta0 t = -4 * Real.log t := by
  unfold eta0
  rw [if_pos (by linarith)]
  have hlog_ge : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlog_ge, Real.log_mul (by norm_num) (by linarith)]
  have hsub : Real.log 2 - (Real.log 2 + Real.log t) = -Real.log t := by ring
  rw [hsub, max_eq_right (by linarith [Real.log_nonpos (by linarith : (0 : ℝ) ≤ t) h2])]
  ring

/-! ### Alternating-sum second-difference identities -/

lemma alternating_full_second_diff {a : ℕ → ℝ} {N : ℕ}
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (haN : ∀ j, N ≤ j → a j = 0) :
    4 * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2)) := by
  have hsplit : ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2)) =
      (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j) -
        2 * (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a (j + 1)) +
        (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a (j + 2)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hs1 : ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a (j + 1) =
      -(∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j) := by
    cases N with
    | zero => simp
    | succ M =>
      have hL : ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * a (j + 1) =
          ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a (j + 1) := by
        rw [Finset.sum_range_succ, haN (M + 1) le_rfl, mul_zero, add_zero]
      have hR : ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * a j =
          ∑ j ∈ Finset.range M, (-1 : ℝ) ^ (j + 1) * a (j + 1) := by
        rw [Finset.sum_range_succ', ha0, mul_zero, add_zero]
      rw [hL, hR, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
  have hs2 : ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a (j + 2) =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j := by
    cases N with
    | zero => simp
    | succ M =>
      cases M with
      | zero => simp [ha0, haN 2 (by omega)]
      | succ K =>
        have hL : ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * a (j + 2) =
            ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * a (j + 2) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            haN (K + 2) (by omega), haN (K + 3) (by omega)]
          ring
        have hR : ∑ j ∈ Finset.range (K + 2), (-1 : ℝ) ^ j * a j =
            ∑ j ∈ Finset.range K, (-1 : ℝ) ^ (j + 2) * a (j + 2) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ', ha0, ha1]
          simp
        rw [hL, hR]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
  rw [hs1, hs2]; ring

lemma alternating_half_second_diff {a : ℕ → ℝ} {k N : ℕ}
    (hkN : k ≤ N) (haN : ∀ j, N ≤ j → a j = 0) :
    4 * ((∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j) - (1 / 2 : ℝ) * (-1 : ℝ) ^ k * a k) =
      (-1 : ℝ) ^ k * (a k - a (k + 1)) +
        ∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2)) := by
  have hshift : ∀ m : ℕ, (∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a (j + m)) =
      (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (N - k), (-1 : ℝ) ^ i * a (k + i + m) := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 h
      rw [Finset.mem_Ico] at hj1 hj2; omega
    · intro i hi
      rw [Finset.mem_range] at hi
      exact ⟨k + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hjk : k + (j - k) = j := by omega
      rw [hjk, ← mul_assoc, ← pow_add, hjk]
  have hshift0 : (∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j) =
      (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (N - k), (-1 : ℝ) ^ i * a (k + i) := by
    simpa only [add_zero] using hshift 0
  have hsplit : ∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2)) =
      (∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j) -
        2 * (∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a (j + 1)) +
        (∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a (j + 2)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, hshift0, hshift 1, hshift 2]
  have hs1_gen : ∀ (M : ℕ) (b : ℕ → ℝ), (∀ i, M ≤ i → b i = 0) →
      ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * b (i + 1) =
        b 0 - ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * b i := by
    intro M b hbM
    cases M with
    | zero => simp [hbM 0 le_rfl]
    | succ R =>
      have hL : ∑ i ∈ Finset.range (R + 1), (-1 : ℝ) ^ i * b (i + 1) =
          ∑ i ∈ Finset.range R, (-1 : ℝ) ^ i * b (i + 1) := by
        rw [Finset.sum_range_succ, hbM (R + 1) le_rfl, mul_zero, add_zero]
      have hR : ∑ i ∈ Finset.range (R + 1), (-1 : ℝ) ^ i * b i =
          b 0 + ∑ i ∈ Finset.range R, (-1 : ℝ) ^ (i + 1) * b (i + 1) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have hneg : ∑ i ∈ Finset.range R, (-1 : ℝ) ^ (i + 1) * b (i + 1) =
          -(∑ i ∈ Finset.range R, (-1 : ℝ) ^ i * b (i + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      rw [hL, hR, hneg]; ring
  have hs2_gen : ∀ (M : ℕ) (b : ℕ → ℝ), (∀ i, M ≤ i → b i = 0) →
      ∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * b (i + 2) =
        (∑ i ∈ Finset.range M, (-1 : ℝ) ^ i * b i) - b 0 + b 1 := by
    intro M b hbM
    cases M with
    | zero => simp [hbM 0 le_rfl, hbM 1 (by omega)]
    | succ R =>
      cases R with
      | zero => simp [hbM 1 (by omega), hbM 2 (by omega)]
      | succ Q =>
        have hL : ∑ i ∈ Finset.range (Q + 2), (-1 : ℝ) ^ i * b (i + 2) =
            ∑ i ∈ Finset.range Q, (-1 : ℝ) ^ i * b (i + 2) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            hbM (Q + 2) (by omega), hbM (Q + 3) (by omega)]
          ring
        have hR : ∑ i ∈ Finset.range (Q + 2), (-1 : ℝ) ^ i * b i =
            b 0 - b 1 + ∑ i ∈ Finset.range Q, (-1 : ℝ) ^ (i + 2) * b (i + 2) := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp; ring
        have hpos : ∑ i ∈ Finset.range Q, (-1 : ℝ) ^ (i + 2) * b (i + 2) =
            ∑ i ∈ Finset.range Q, (-1 : ℝ) ^ i * b (i + 2) := by
          refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
        rw [hL, hR, hpos]; ring
  let b : ℕ → ℝ := fun i => a (k + i)
  have hbM : ∀ i, N - k ≤ i → b i = 0 := fun i hi => haN (k + i) (by omega)
  change 4 * ((-1 : ℝ) ^ k * (∑ i ∈ Finset.range (N - k), (-1 : ℝ) ^ i * b i) - (1 / 2 : ℝ) * (-1 : ℝ) ^ k * b 0) =
    (-1 : ℝ) ^ k * (b 0 - b 1) +
      ((-1 : ℝ) ^ k * (∑ i ∈ Finset.range (N - k), (-1 : ℝ) ^ i * b i) -
        2 * ((-1 : ℝ) ^ k * (∑ i ∈ Finset.range (N - k), (-1 : ℝ) ^ i * b (i + 1))) +
        (-1 : ℝ) ^ k * (∑ i ∈ Finset.range (N - k), (-1 : ℝ) ^ i * b (i + 2)))
  rw [hs1_gen (N - k) b hbM, hs2_gen (N - k) b hbM]; ring

/-! ### Telescoping bound on `∑ |Δ² a j|` for piecewise concave/convex sequences -/

private lemma sum_second_diff_telescope (a : ℕ → ℝ) (p q : ℕ) (hpq : p ≤ q) :
    ∑ j ∈ Finset.Ico p q, (a j - 2 * a (j + 1) + a (j + 2)) =
      (a p - a (p + 1)) - (a q - a (q + 1)) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma sum_abs_second_diff_of_nonpos {a : ℕ → ℝ} {L : ℝ} {p q : ℕ}
    (hpq : p ≤ q) (hL : ∀ j, |a (j + 1) - a j| ≤ L)
    (hsign : ∀ j ∈ Finset.Ico p q, a j - 2 * a (j + 1) + a (j + 2) ≤ 0) :
    ∑ j ∈ Finset.Ico p q, |a j - 2 * a (j + 1) + a (j + 2)| ≤ 2 * L := by
  have heq : ∑ j ∈ Finset.Ico p q, |a j - 2 * a (j + 1) + a (j + 2)| =
      -(∑ j ∈ Finset.Ico p q, (a j - 2 * a (j + 1) + a (j + 2))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => abs_of_nonpos (hsign j hj)
  rw [heq, sum_second_diff_telescope a p q hpq]
  have h1 : |a (p + 1) - a p| ≤ L := hL p
  have h2 : |a (q + 1) - a q| ≤ L := hL q
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

lemma sum_abs_second_diff_of_nonneg {a : ℕ → ℝ} {L : ℝ} {p q : ℕ}
    (hpq : p ≤ q) (hL : ∀ j, |a (j + 1) - a j| ≤ L)
    (hsign : ∀ j ∈ Finset.Ico p q, 0 ≤ a j - 2 * a (j + 1) + a (j + 2)) :
    ∑ j ∈ Finset.Ico p q, |a j - 2 * a (j + 1) + a (j + 2)| ≤ 2 * L := by
  have heq : ∑ j ∈ Finset.Ico p q, |a j - 2 * a (j + 1) + a (j + 2)| =
      ∑ j ∈ Finset.Ico p q, (a j - 2 * a (j + 1) + a (j + 2)) :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (hsign j hj)
  rw [heq, sum_second_diff_telescope a p q hpq]
  have h1 : |a (p + 1) - a p| ≤ L := hL p
  have h2 : |a (q + 1) - a q| ≤ L := hL q
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]

/-- General bound: if `a j = φ (2*j + 1)` vanishes outside `(A, B)`, is concave on `[A, M]`
and convex on `[M, B]`, and has step-1 Lipschitz bound `|a (j+1) - a j| ≤ L`,
then `∑_{j < N} |Δ² a j| ≤ 16 * L`. -/
lemma sum_abs_second_diff_piecewise {a : ℕ → ℝ} {L A M B : ℝ} {N : ℕ}
    (hL0 : 0 ≤ L) (hL : ∀ j, |a (j + 1) - a j| ≤ L)
    (_hA0 : 0 ≤ A) (hAM : A ≤ M) (hMB : M ≤ B)
    (hzeroL : ∀ j : ℕ, 2 * (j : ℝ) + 1 ≤ A → a j = 0)
    (hzeroR : ∀ j : ℕ, B ≤ 2 * (j : ℝ) + 1 → a j = 0)
    (hconc : ∀ j : ℕ, A ≤ 2 * (j : ℝ) + 1 → 2 * ((j + 2 : ℕ) : ℝ) + 1 ≤ M → a j - 2 * a (j + 1) + a (j + 2) ≤ 0)
    (hconv : ∀ j : ℕ, M ≤ 2 * (j : ℝ) + 1 → 2 * ((j + 2 : ℕ) : ℝ) + 1 ≤ B → 0 ≤ a j - 2 * a (j + 1) + a (j + 2)) :
    ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| ≤ 16 * L := by
  let D : ℕ → ℝ := fun j => |a j - 2 * a (j + 1) + a (j + 2)|
  have hD_le : ∀ j, D j ≤ 2 * L := fun j => by
    have heq : a j - 2 * a (j + 1) + a (j + 2) = (a (j + 2) - a (j + 1)) - (a (j + 1) - a j) := by ring
    dsimp only [D]; rw [heq]
    linarith [abs_sub (a (j + 2) - a (j + 1)) (a (j + 1) - a j), hL (j + 1), hL j]
  let jA : ℕ := Nat.ceil ((A - 1) / 2)
  let jM : ℕ := Nat.ceil ((M - 1) / 2)
  let jB : ℕ := Nat.ceil ((B - 1) / 2)
  have hAM_j : jA ≤ jM := Nat.ceil_mono (by linarith)
  have hMB_j : jM ≤ jB := Nat.ceil_mono (by linarith)
  have hjA_ge : ∀ j : ℕ, jA ≤ j → A ≤ 2 * (j : ℝ) + 1 := by
    intro j hj
    have h1 : (A - 1) / 2 ≤ (jA : ℝ) := Nat.le_ceil _
    have h2 : (jA : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hjA_lt : ∀ j : ℕ, j + 2 < jA → 2 * ((j + 2 : ℕ) : ℝ) + 1 ≤ A := by
    intro j hj
    have h2 : ((j + 2 : ℕ) : ℝ) < (A - 1) / 2 := (Nat.lt_ceil).mp hj
    linarith
  have hjM_ge : ∀ j : ℕ, jM ≤ j → M ≤ 2 * (j : ℝ) + 1 := by
    intro j hj
    have h1 : (M - 1) / 2 ≤ (jM : ℝ) := Nat.le_ceil _
    have h2 : (jM : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hjM_le : ∀ j : ℕ, j + 2 < jM → 2 * ((j + 2 : ℕ) : ℝ) + 1 ≤ M := by
    intro j hj
    have h2 : ((j + 2 : ℕ) : ℝ) < (M - 1) / 2 := (Nat.lt_ceil).mp hj
    linarith
  have hjB_ge : ∀ j : ℕ, jB ≤ j → B ≤ 2 * (j : ℝ) + 1 := by
    intro j hj
    have h1 : (B - 1) / 2 ≤ (jB : ℝ) := Nat.le_ceil _
    have h2 : (jB : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hjB_le : ∀ j : ℕ, j + 2 < jB → 2 * ((j + 2 : ℕ) : ℝ) + 1 ≤ B := by
    intro j hj
    have h2 : ((j + 2 : ℕ) : ℝ) < (B - 1) / 2 := (Nat.lt_ceil).mp hj
    linarith
  let S1 : Finset ℕ := Finset.Ico jA (jM - 2)
  let S2 : Finset ℕ := Finset.Ico jM (jB - 2)
  let T1 : Finset ℕ := Finset.Ico (jA - 2) jA
  let T2 : Finset ℕ := Finset.Ico (jM - 2) jM
  let T3 : Finset ℕ := Finset.Ico (jB - 2) jB
  have hcover : ∀ j ∈ Finset.range N, D j = 0 ∨ j ∈ S1 ∨ j ∈ S2 ∨ j ∈ T1 ∨ j ∈ T2 ∨ j ∈ T3 := by
    intro j _
    by_cases h1 : j + 2 < jA
    · left
      have h2 := hjA_lt j h1
      have h0 := hzeroL j (by push_cast at h2; linarith)
      have h01 := hzeroL (j + 1) (by push_cast at h2 ⊢; linarith)
      have h02 := hzeroL (j + 2) h2
      simp [D, h0, h01, h02]
    · by_cases h2 : j < jA
      · right; right; right; left; exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
      · by_cases h3 : j < jM - 2
        · right; left; exact Finset.mem_Ico.mpr ⟨by omega, h3⟩
        · by_cases h4 : j < jM
          · right; right; right; right; left; exact Finset.mem_Ico.mpr ⟨by omega, h4⟩
          · by_cases h5 : j < jB - 2
            · right; right; left; exact Finset.mem_Ico.mpr ⟨by omega, h5⟩
            · by_cases h6 : j < jB
              · right; right; right; right; right; exact Finset.mem_Ico.mpr ⟨by omega, h6⟩
              · left
                have hge := hjB_ge j (by omega)
                have h0 := hzeroR j hge
                have h01 := hzeroR (j + 1) (by push_cast; linarith)
                have h02 := hzeroR (j + 2) (by push_cast; linarith)
                simp [D, h0, h01, h02]
  have hsub : ∑ j ∈ Finset.range N, D j ≤
      (∑ j ∈ S1, D j) + (∑ j ∈ S2, D j) + (∑ j ∈ T1, D j) + (∑ j ∈ T2, D j) + (∑ j ∈ T3, D j) := by
    have hnn : ∀ j, 0 ≤ D j := fun j => abs_nonneg _
    have hU : ∑ j ∈ Finset.range N, D j ≤ ∑ j ∈ S1 ∪ S2 ∪ T1 ∪ T2 ∪ T3, D j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j ∈ S1 ∪ S2 ∪ T1 ∪ T2 ∪ T3)]
      have hzero_rest : ∑ j ∈ (Finset.range N).filter (fun j => j ∉ S1 ∪ S2 ∪ T1 ∪ T2 ∪ T3), D j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        rcases hcover j hj.1 with h0 | h | h | h | h | h
        · exact h0
        · exfalso; exact hj.2 (by simp [h])
        · exfalso; exact hj.2 (by simp [h])
        · exfalso; exact hj.2 (by simp [h])
        · exfalso; exact hj.2 (by simp [h])
        · exfalso; exact hj.2 (by simp [h])
      rw [hzero_rest, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => (Finset.mem_filter.mp hj).2) (fun j _ _ => hnn j)
    have hunion : ∀ X Y : Finset ℕ, ∑ j ∈ X ∪ Y, D j ≤ (∑ j ∈ X, D j) + (∑ j ∈ Y, D j) := by
      intro X Y
      have h1 := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := D)
      have h2 : 0 ≤ ∑ j ∈ X ∩ Y, D j := Finset.sum_nonneg fun j _ => hnn j
      linarith
    calc ∑ j ∈ Finset.range N, D j
        ≤ ∑ j ∈ S1 ∪ S2 ∪ T1 ∪ T2 ∪ T3, D j := hU
      _ ≤ (∑ j ∈ S1 ∪ S2 ∪ T1 ∪ T2, D j) + (∑ j ∈ T3, D j) := hunion _ _
      _ ≤ (∑ j ∈ S1 ∪ S2 ∪ T1, D j) + (∑ j ∈ T2, D j) + (∑ j ∈ T3, D j) := by linarith [hunion (S1 ∪ S2 ∪ T1) T2]
      _ ≤ (∑ j ∈ S1 ∪ S2, D j) + (∑ j ∈ T1, D j) + (∑ j ∈ T2, D j) + (∑ j ∈ T3, D j) := by linarith [hunion (S1 ∪ S2) T1]
      _ ≤ (∑ j ∈ S1, D j) + (∑ j ∈ S2, D j) + (∑ j ∈ T1, D j) + (∑ j ∈ T2, D j) + (∑ j ∈ T3, D j) := by linarith [hunion S1 S2]
  have hS1 : ∑ j ∈ S1, D j ≤ 2 * L := by
    by_cases hle : jA ≤ jM - 2
    · exact sum_abs_second_diff_of_nonpos hle hL fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact hconc j (hjA_ge j hj.1) (hjM_le j (by omega))
    · have : S1 = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this, Finset.sum_empty]; linarith
  have hS2 : ∑ j ∈ S2, D j ≤ 2 * L := by
    by_cases hle : jM ≤ jB - 2
    · exact sum_abs_second_diff_of_nonneg hle hL fun j hj => by
        rw [Finset.mem_Ico] at hj
        exact hconv j (hjM_ge j hj.1) (hjB_le j (by omega))
    · have : S2 = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this, Finset.sum_empty]; linarith
  have hT_bound : ∀ c : ℕ, ∑ j ∈ Finset.Ico (c - 2) c, D j ≤ 4 * L := by
    intro c
    calc ∑ j ∈ Finset.Ico (c - 2) c, D j
        ≤ ∑ _j ∈ Finset.Ico (c - 2) c, (2 * L) := Finset.sum_le_sum fun j _ => hD_le j
      _ = ((Finset.Ico (c - 2) c).card : ℝ) * (2 * L) := by simp [nsmul_eq_mul]
      _ ≤ 2 * (2 * L) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [Nat.card_Ico]; exact_mod_cast (by omega : c - (c - 2) ≤ 2)
      _ = 4 * L := by ring
  linarith [hsub, hS1, hS2, hT_bound jA, hT_bound jM, hT_bound jB]

/-! ### Piecewise Lipschitz & concavity/convexity of `g_d(t) = η₀(dt/x)` and `f_d(t) = log(t) η₀(dt/x)` -/

private lemma lipschitz_four_pieces {φ : ℝ → ℝ} {K A M B : ℝ}
    (hK : 0 ≤ K) (_hAM : A ≤ M) (_hMB : M ≤ B)
    (hL : ∀ t, t ≤ A → φ t = 0)
    (hR : ∀ t, B ≤ t → φ t = 0)
    (h1 : ∀ u v, A ≤ u → u ≤ v → v ≤ M → |φ v - φ u| ≤ K * (v - u))
    (h2 : ∀ u v, M ≤ u → u ≤ v → v ≤ B → |φ v - φ u| ≤ K * (v - u)) :
    ∀ u v, u ≤ v → |φ v - φ u| ≤ K * (v - u) := by
  have hAM_sub : ∀ u v, u ≤ v → v ≤ M → |φ v - φ u| ≤ K * (v - u) := by
    intro u v huv hvM
    by_cases hvA : v ≤ A
    · rw [hL u (le_trans huv hvA), hL v hvA, sub_self, abs_zero]
      exact mul_nonneg hK (sub_nonneg.mpr huv)
    · by_cases huA : u ≤ A
      · rw [hL u huA, ← hL A le_rfl]
        have := h1 A v le_rfl (le_of_not_ge hvA) hvM
        nlinarith
      · exact h1 u v (le_of_not_ge huA) huv hvM
  have hMB_sub : ∀ u v, M ≤ u → u ≤ v → |φ v - φ u| ≤ K * (v - u) := by
    intro u v hMu huv
    by_cases huB : B ≤ u
    · rw [hR u huB, hR v (le_trans huB huv), sub_self, abs_zero]
      exact mul_nonneg hK (sub_nonneg.mpr huv)
    · by_cases hvB : B ≤ v
      · rw [hR v hvB, ← hR B le_rfl]
        have := h2 u B hMu (le_of_not_ge huB) le_rfl
        nlinarith
      · exact h2 u v hMu huv (le_of_not_ge hvB)
  intro u v huv
  by_cases hvM : v ≤ M
  · exact hAM_sub u v huv hvM
  · by_cases hMu : M ≤ u
    · exact hMB_sub u v hMu huv
    · have h1' := hAM_sub u M (le_of_not_ge hMu) le_rfl
      have h2' := hMB_sub M v le_rfl (le_of_not_ge hvM)
      have htri : |φ v - φ u| ≤ |φ v - φ M| + |φ M - φ u| := by
        simpa [sub_add_sub_cancel] using abs_add_le (φ v - φ M) (φ M - φ u)
      linarith

private lemma mvt_lipschitz_Icc {φ φ' : ℝ → ℝ} {K a b : ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hbound : ∀ t ∈ Icc a b, |φ' t| ≤ K) :
    ∀ u v, a ≤ u → u ≤ v → v ≤ b → |φ v - φ u| ≤ K * (v - u) := by
  intro u v hau huv hvb
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hcont : ContinuousOn φ (Icc u v) := fun t ht =>
      (hderiv t ⟨le_trans hau ht.1, le_trans ht.2 hvb⟩).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo u v, HasDerivAt φ (φ' t) t := fun t ht =>
      hderiv t ⟨le_trans hau ht.1.le, le_trans ht.2.le hvb⟩
    rcases exists_hasDerivAt_eq_slope φ φ' hlt hcont hd with ⟨c, hc, hslope⟩
    have hdiff : φ v - φ u = φ' c * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hne] at hslope
      exact hslope.symm
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨le_trans hau hc.1.le, le_trans hc.2.le hvb⟩)
      (sub_pos.mpr hlt).le

private lemma second_diff_nonpos_of_antitone_deriv {φ φ' : ℝ → ℝ} {a b t : ℝ}
    (hderiv : ∀ y ∈ Icc a b, HasDerivAt φ (φ' y) y)
    (hanti : AntitoneOn φ' (Icc a b))
    (ht1 : a ≤ t) (ht2 : t + 4 ≤ b) :
    φ t - 2 * φ (t + 2) + φ (t + 4) ≤ 0 := by
  have hcont1 : ContinuousOn φ (Icc t (t + 2)) := fun y hy =>
    (hderiv y ⟨le_trans ht1 hy.1, le_trans hy.2 (by linarith)⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn φ (Icc (t + 2) (t + 4)) := fun y hy =>
    (hderiv y ⟨le_trans ht1 (by linarith [hy.1]), le_trans hy.2 ht2⟩).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope φ φ' (by linarith : t < t + 2) hcont1
    (fun y hy => hderiv y ⟨le_trans ht1 hy.1.le, le_trans hy.2.le (by linarith)⟩) with ⟨c1, hc1, hs1⟩
  rcases exists_hasDerivAt_eq_slope φ φ' (by linarith : t + 2 < t + 4) hcont2
    (fun y hy => hderiv y ⟨le_trans ht1 (by linarith [hy.1]), le_trans hy.2.le ht2⟩) with ⟨c2, hc2, hs2⟩
  have h1 : φ (t + 2) - φ t = 2 * φ' c1 := by
    have : t + 2 - t = 2 := by ring
    rw [this] at hs1; linarith
  have h2 : φ (t + 4) - φ (t + 2) = 2 * φ' c2 := by
    have : t + 4 - (t + 2) = 2 := by ring
    rw [this] at hs2; linarith
  have hle : φ' c2 ≤ φ' c1 :=
    hanti ⟨le_trans ht1 hc1.1.le, le_trans hc1.2.le (by linarith)⟩
      ⟨le_trans ht1 (by linarith [hc2.1]), le_trans hc2.2.le ht2⟩ (by linarith [hc1.2, hc2.1])
  linarith

private lemma second_diff_nonneg_of_monotone_deriv {φ φ' : ℝ → ℝ} {a b t : ℝ}
    (hderiv : ∀ y ∈ Icc a b, HasDerivAt φ (φ' y) y)
    (hmono : MonotoneOn φ' (Icc a b))
    (ht1 : a ≤ t) (ht2 : t + 4 ≤ b) :
    0 ≤ φ t - 2 * φ (t + 2) + φ (t + 4) := by
  have hcont1 : ContinuousOn φ (Icc t (t + 2)) := fun y hy =>
    (hderiv y ⟨le_trans ht1 hy.1, le_trans hy.2 (by linarith)⟩).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn φ (Icc (t + 2) (t + 4)) := fun y hy =>
    (hderiv y ⟨le_trans ht1 (by linarith [hy.1]), le_trans hy.2 ht2⟩).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope φ φ' (by linarith : t < t + 2) hcont1
    (fun y hy => hderiv y ⟨le_trans ht1 hy.1.le, le_trans hy.2.le (by linarith)⟩) with ⟨c1, hc1, hs1⟩
  rcases exists_hasDerivAt_eq_slope φ φ' (by linarith : t + 2 < t + 4) hcont2
    (fun y hy => hderiv y ⟨le_trans ht1 (by linarith [hy.1]), le_trans hy.2.le ht2⟩) with ⟨c2, hc2, hs2⟩
  have h1 : φ (t + 2) - φ t = 2 * φ' c1 := by
    have : t + 2 - t = 2 := by ring
    rw [this] at hs1; linarith
  have h2 : φ (t + 4) - φ (t + 2) = 2 * φ' c2 := by
    have : t + 4 - (t + 2) = 2 := by ring
    rw [this] at hs2; linarith
  have hle : φ' c1 ≤ φ' c2 :=
    hmono ⟨le_trans ht1 hc1.1.le, le_trans hc1.2.le (by linarith)⟩
      ⟨le_trans ht1 (by linarith [hc2.1]), le_trans hc2.2.le ht2⟩ (by linarith [hc1.2, hc2.1])
  linarith

/-! ### Explicit bounds on `g_d` (for `S0`) and `f_d` (for `S1` and `K`) -/

lemma sum_abs_second_diff_g {x : ℝ} {d N : ℕ} (hx : 0 < x) (hd : 0 < d) :
    let a : ℕ → ℝ := fun j => eta0 ((d : ℝ) * (2 * j + 1 : ℝ) / x)
    (∀ j, |a (j + 1) - a j| ≤ 32 * (d : ℝ) / x) ∧
    (∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| ≤ 512 * (d : ℝ) / x) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let A : ℝ := x / (4 * d)
  let M : ℝ := x / (2 * d)
  let B : ℝ := x / d
  have hA0 : 0 < A := by positivity
  have hAM : A ≤ M := by simp only [A, M]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hMB : M ≤ B := by simp only [M, B]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  let φ : ℝ → ℝ := fun t => eta0 ((d : ℝ) * t / x)
  let φ1 : ℝ → ℝ := fun t => 4 * Real.log (4 * ((d : ℝ) * t / x))
  let φ2 : ℝ → ℝ := fun t => -4 * Real.log ((d : ℝ) * t / x)
  have hφ1_eq : ∀ t ∈ Icc A M, φ t = φ1 t := fun t ht => by
    apply eta0_on_left
    · rw [div_le_div_iff₀ (by norm_num) hx]; have := ht.1; simp only [A] at this
      rw [div_le_iff₀ (by positivity)] at this; linarith
    · rw [div_le_div_iff₀ hx (by norm_num)]; have := ht.2; simp only [M] at this
      rw [le_div_iff₀ (by positivity)] at this; linarith
  have hφ2_eq : ∀ t ∈ Icc M B, φ t = φ2 t := fun t ht => by
    apply eta0_on_right
    · rw [div_le_div_iff₀ (by norm_num) hx]; have := ht.1; simp only [M] at this
      rw [div_le_iff₀ (by positivity)] at this; linarith
    · rw [div_le_one hx]; have := ht.2; simp only [B] at this
      rw [le_div_iff₀ hd0] at this; linarith
  have hderiv1 : ∀ t ∈ Icc A M, HasDerivAt φ1 (4 / t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hmul : HasDerivAt (fun y : ℝ => (4 * (d : ℝ) / x) * y) (4 * (d : ℝ) / x) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * (d : ℝ) / x)
    have hlog := (Real.hasDerivAt_log (by positivity : (4 * (d : ℝ) / x) * t ≠ 0)).comp t hmul
    have heq : (fun y : ℝ => 4 * Real.log (4 * ((d : ℝ) * y / x))) =
        fun y : ℝ => 4 * Real.log ((4 * (d : ℝ) / x) * y) := by
      ext y; congr 2; ring
    rw [show φ1 = fun y : ℝ => 4 * Real.log ((4 * (d : ℝ) / x) * y) from heq]
    refine (hlog.const_mul 4).congr_deriv ?_
    field_simp [ht0.ne', hd0.ne', hx.ne']
  have hderiv2 : ∀ t ∈ Icc M B, HasDerivAt φ2 (-4 / t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) ht.1
    have hmul : HasDerivAt (fun y : ℝ => ((d : ℝ) / x) * y) ((d : ℝ) / x) t := by
      simpa using (hasDerivAt_id t).const_mul ((d : ℝ) / x)
    have hlog := (Real.hasDerivAt_log (by positivity : ((d : ℝ) / x) * t ≠ 0)).comp t hmul
    have heq : (fun y : ℝ => -4 * Real.log ((d : ℝ) * y / x)) =
        fun y : ℝ => (-4) * Real.log (((d : ℝ) / x) * y) := by
      ext y; congr 2; ring
    rw [show φ2 = fun y : ℝ => (-4) * Real.log (((d : ℝ) / x) * y) from heq]
    refine (hlog.const_mul (-4)).congr_deriv ?_
    field_simp [ht0.ne', hd0.ne', hx.ne']
  have hlip : ∀ u v, u ≤ v → |φ v - φ u| ≤ (16 * (d : ℝ) / x) * (v - u) := by
    refine lipschitz_four_pieces (A := A) (M := M) (B := B) (by positivity) hAM hMB ?_ ?_ ?_ ?_
    · intro t ht; apply eta0_eq_zero_of_le_quarter
      rw [div_le_div_iff₀ hx (by norm_num)]; simp only [A] at ht
      rw [le_div_iff₀ (by positivity)] at ht; linarith
    · intro t ht; apply eta0_eq_zero_of_one_le
      rw [one_le_div hx]; simp only [B] at ht
      rw [div_le_iff₀ hd0] at ht; linarith
    · intro u v hu huv hv
      rw [hφ1_eq u ⟨hu, le_trans huv hv⟩, hφ1_eq v ⟨le_trans hu huv, hv⟩]
      refine mvt_lipschitz_Icc hderiv1 (fun t ht => ?_) u v hu huv hv
      have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
      rw [abs_of_pos (by positivity)]
      have h4A : 4 / A = 16 * (d : ℝ) / x := by simp only [A]; field_simp [hd0.ne', hx.ne']; ring
      rw [← h4A]; exact div_le_div_of_nonneg_left (by norm_num) hA0 ht.1
    · intro u v hu huv hv
      rw [hφ2_eq u ⟨hu, le_trans huv hv⟩, hφ2_eq v ⟨le_trans hu huv, hv⟩]
      refine mvt_lipschitz_Icc hderiv2 (fun t ht => ?_) u v hu huv hv
      have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) ht.1
      rw [show -4 / t = -(4 / t) by ring, abs_neg, abs_of_pos (by positivity)]
      have h4A : 4 / A = 16 * (d : ℝ) / x := by simp only [A]; field_simp [hd0.ne', hx.ne']; ring
      rw [← h4A]; exact div_le_div_of_nonneg_left (by norm_num) hA0 (le_trans hAM ht.1)
  have hstep : ∀ j : ℕ, |φ (2 * ((j + 1 : ℕ) : ℝ) + 1) - φ (2 * (j : ℝ) + 1)| ≤ 32 * (d : ℝ) / x := fun j => by
    have h := hlip (2 * (j : ℝ) + 1) (2 * ((j + 1 : ℕ) : ℝ) + 1) (by push_cast; linarith)
    have h2 : (2 * ((j + 1 : ℕ) : ℝ) + 1) - (2 * (j : ℝ) + 1) = 2 := by push_cast; ring
    rw [h2] at h
    linarith [show 16 * (d : ℝ) / x * 2 = 32 * (d : ℝ) / x by ring]
  refine ⟨fun j => by simpa [φ] using hstep j, ?_⟩
  have hpw := sum_abs_second_diff_piecewise (a := fun j : ℕ => φ (2 * (j : ℝ) + 1)) (L := 32 * (d : ℝ) / x)
    (A := A) (M := M) (B := B) (N := N) (by positivity) (fun j => hstep j) hA0.le hAM hMB
    (fun j hj => eta0_eq_zero_of_le_quarter (by
      rw [div_le_div_iff₀ hx (by norm_num)]; simp only [A] at hj
      rw [le_div_iff₀ (by positivity)] at hj; linarith))
    (fun j hj => eta0_eq_zero_of_one_le (by
      rw [one_le_div hx]; simp only [B] at hj
      rw [div_le_iff₀ hd0] at hj; linarith))
    (fun j h1 h2 => by
      have ht2 : (2 * (j : ℝ) + 1) + 4 ≤ M := by push_cast at h2; linarith
      have heq0 : φ (2 * (j : ℝ) + 1) = φ1 (2 * (j : ℝ) + 1) := hφ1_eq _ ⟨h1, by linarith⟩
      have heq1 : φ (2 * ((j + 1 : ℕ) : ℝ) + 1) = φ1 ((2 * (j : ℝ) + 1) + 2) := by
        rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 2 by push_cast; ring]
        exact hφ1_eq _ ⟨by linarith, by linarith⟩
      have heq2 : φ (2 * ((j + 2 : ℕ) : ℝ) + 1) = φ1 ((2 * (j : ℝ) + 1) + 4) := by
        rw [show (2 * ((j + 2 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 4 by push_cast; ring]
        exact hφ1_eq _ ⟨by linarith, ht2⟩
      rw [heq0, heq1, heq2]
      refine second_diff_nonpos_of_antitone_deriv hderiv1 (fun u hu v hv huv => ?_) h1 ht2
      exact div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le hA0 hu.1) huv)
    (fun j h1 h2 => by
      have ht2 : (2 * (j : ℝ) + 1) + 4 ≤ B := by push_cast at h2; linarith
      have heq0 : φ (2 * (j : ℝ) + 1) = φ2 (2 * (j : ℝ) + 1) := hφ2_eq _ ⟨h1, by linarith⟩
      have heq1 : φ (2 * ((j + 1 : ℕ) : ℝ) + 1) = φ2 ((2 * (j : ℝ) + 1) + 2) := by
        rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 2 by push_cast; ring]
        exact hφ2_eq _ ⟨by linarith, by linarith⟩
      have heq2 : φ (2 * ((j + 2 : ℕ) : ℝ) + 1) = φ2 ((2 * (j : ℝ) + 1) + 4) := by
        rw [show (2 * ((j + 2 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 4 by push_cast; ring]
        exact hφ2_eq _ ⟨by linarith, ht2⟩
      rw [heq0, heq1, heq2]
      refine second_diff_nonneg_of_monotone_deriv hderiv2 (fun u hu v hv huv => ?_) h1 ht2
      have hdiv : 4 / v ≤ 4 / u :=
        div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) hu.1) huv
      linarith [show -4 / u = -(4 / u) by ring, show -4 / v = -(4 / v) by ring])
  have h512 : 16 * (32 * (d : ℝ) / x) = 512 * (d : ℝ) / x := by ring
  rw [h512] at hpw
  exact hpw

private lemma two_lt_log_eighteen : (2 : ℝ) < Real.log 18 := by
  have he : Real.exp 2 < 18 := by
    have h1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h2 : (Real.exp 1) ^ 2 < (3 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact he

lemma sum_abs_second_diff_f {x : ℝ} {d N : ℕ} (hx : 1 ≤ x) (hd : 0 < d) (hA18 : 18 ≤ x / (4 * d)) :
    let a : ℕ → ℝ := fun j => Real.log (2 * (j : ℝ) + 1) * eta0 ((d : ℝ) * (2 * (j : ℝ) + 1) / x)
    (∀ j, |a (j + 1) - a j| ≤ 64 * (d : ℝ) / x * Real.log x) ∧
    (∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| ≤ 1024 * (d : ℝ) / x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let A : ℝ := x / (4 * d)
  let M : ℝ := x / (2 * d)
  let B : ℝ := x / d
  have hA18' : 18 ≤ A := hA18
  have hA0 : 0 < A := by linarith
  have hAM : A ≤ M := by simp only [A, M]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hMB : M ≤ B := by simp only [M, B]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hB_le_x : B ≤ x := by simp only [B]; exact div_le_self hx0.le hd1
  let φ : ℝ → ℝ := fun t => Real.log t * eta0 ((d : ℝ) * t / x)
  let φ1 : ℝ → ℝ := fun t => 4 * Real.log t * Real.log (4 * ((d : ℝ) * t / x))
  let φ1' : ℝ → ℝ := fun t => (4 / t) * (Real.log (4 * ((d : ℝ) * t / x)) + Real.log t)
  let φ2 : ℝ → ℝ := fun t => -4 * Real.log t * Real.log ((d : ℝ) * t / x)
  let φ2' : ℝ → ℝ := fun t => -(4 / t) * (Real.log ((d : ℝ) * t / x) + Real.log t)
  have hφ1_eq : ∀ t ∈ Icc A M, φ t = φ1 t := fun t ht => by
    simp only [φ, φ1]
    rw [eta0_on_left
      (by rw [div_le_div_iff₀ (by norm_num) hx0]; have := ht.1; simp only [A] at this; rw [div_le_iff₀ (by positivity)] at this; linarith)
      (by rw [div_le_div_iff₀ hx0 (by norm_num)]; have := ht.2; simp only [M] at this; rw [le_div_iff₀ (by positivity)] at this; linarith)]
    ring
  have hφ2_eq : ∀ t ∈ Icc M B, φ t = φ2 t := fun t ht => by
    simp only [φ, φ2]
    rw [eta0_on_right
      (by rw [div_le_div_iff₀ (by norm_num) hx0]; have := ht.1; simp only [M] at this; rw [div_le_iff₀ (by positivity)] at this; linarith)
      (by rw [div_le_one hx0]; have := ht.2; simp only [B] at this; rw [le_div_iff₀ hd0] at this; linarith)]
    ring
  have hderiv1 : ∀ t ∈ Icc A M, HasDerivAt φ1 (φ1' t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    have hlog1 : HasDerivAt (fun y : ℝ => 4 * Real.log y) (4 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul 4
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log (4 * ((d : ℝ) * y / x))) (t⁻¹) t := by
      have heq : (fun y : ℝ => Real.log (4 * ((d : ℝ) * y / x))) = fun y => Real.log ((4 * (d : ℝ) / x) * y) := by
        ext y; congr 1; ring
      rw [heq]
      have hmul : HasDerivAt (fun y : ℝ => (4 * (d : ℝ) / x) * y) (4 * (d : ℝ) / x) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * (d : ℝ) / x)
      refine ((Real.hasDerivAt_log (by positivity)).comp t hmul).congr_deriv ?_
      field_simp [ht0.ne', hd0.ne', hx0.ne']
    refine (hlog1.mul hlog2).congr_deriv ?_
    simp only [φ1']
    field_simp [ht0.ne']
  have hderiv2 : ∀ t ∈ Icc M B, HasDerivAt φ2 (φ2' t) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) ht.1
    have hlog1 : HasDerivAt (fun y : ℝ => -4 * Real.log y) (-4 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul (-4)
    have hlog2 : HasDerivAt (fun y : ℝ => Real.log ((d : ℝ) * y / x)) (t⁻¹) t := by
      have heq : (fun y : ℝ => Real.log ((d : ℝ) * y / x)) = fun y => Real.log (((d : ℝ) / x) * y) := by
        ext y; congr 1; ring
      rw [heq]
      have hmul : HasDerivAt (fun y : ℝ => ((d : ℝ) / x) * y) ((d : ℝ) / x) t := by
        simpa using (hasDerivAt_id t).const_mul ((d : ℝ) / x)
      refine ((Real.hasDerivAt_log (by positivity)).comp t hmul).congr_deriv ?_
      field_simp [ht0.ne', hd0.ne', hx0.ne']
    refine (hlog1.mul hlog2).congr_deriv ?_
    simp only [φ2']
    field_simp [ht0.ne']
    ring
  have hlip : ∀ u v, u ≤ v → |φ v - φ u| ≤ (32 * (d : ℝ) / x * Real.log x) * (v - u) := by
    refine lipschitz_four_pieces (A := A) (M := M) (B := B) (by positivity) hAM hMB ?_ ?_ ?_ ?_
    · intro t ht; simp only [φ]
      rw [eta0_eq_zero_of_le_quarter (by
        rw [div_le_div_iff₀ hx0 (by norm_num)]; simp only [A] at ht; rw [le_div_iff₀ (by positivity)] at ht; linarith),
        mul_zero]
    · intro t ht; simp only [φ]
      rw [eta0_eq_zero_of_one_le (by
        rw [one_le_div hx0]; simp only [B] at ht; rw [div_le_iff₀ hd0] at ht; linarith),
        mul_zero]
    · intro u v hu huv hv
      rw [hφ1_eq u ⟨hu, le_trans huv hv⟩, hφ1_eq v ⟨le_trans hu huv, hv⟩]
      refine mvt_lipschitz_Icc hderiv1 (fun t ht => ?_) u v hu huv hv
      have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
      have hdt1 : 1 ≤ 4 * ((d : ℝ) * t / x) := by
        have := ht.1; simp only [A] at this; rw [div_le_iff₀ (by positivity)] at this
        rw [show 4 * ((d : ℝ) * t / x) = (4 * (d : ℝ) * t) / x by ring, one_le_div hx0]; linarith
      have hdt2 : 4 * ((d : ℝ) * t / x) ≤ 2 := by
        have := ht.2; simp only [M] at this; rw [le_div_iff₀ (by positivity)] at this
        rw [show 4 * ((d : ℝ) * t / x) = (4 * (d : ℝ) * t) / x by ring, div_le_iff₀ hx0]; linarith
      have hlt_x : t ≤ x := le_trans (le_trans ht.2 hMB) hB_le_x
      have hlog_t : Real.log t ≤ Real.log x := Real.log_le_log ht0 hlt_x
      have hlog_t_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1, hA18'])
      have hlog_dt_nn : 0 ≤ Real.log (4 * ((d : ℝ) * t / x)) := Real.log_nonneg hdt1
      have hlog_dt_le : Real.log (4 * ((d : ℝ) * t / x)) ≤ Real.log x :=
        Real.log_le_log (by linarith) (by linarith [ht.1, hA18', hlt_x])
      simp only [φ1']
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      have h4t : 4 / t ≤ 16 * (d : ℝ) / x := by
        have h4A : 4 / A = 16 * (d : ℝ) / x := by simp only [A]; field_simp [hd0.ne', hx0.ne']; ring
        rw [← h4A]; exact div_le_div_of_nonneg_left (by norm_num) hA0 ht.1
      calc (4 / t) * (Real.log (4 * ((d : ℝ) * t / x)) + Real.log t)
          ≤ (16 * (d : ℝ) / x) * (2 * Real.log x) :=
            mul_le_mul h4t (by linarith) (by linarith) (by positivity)
        _ = 32 * (d : ℝ) / x * Real.log x := by ring
    · intro u v hu huv hv
      rw [hφ2_eq u ⟨hu, le_trans huv hv⟩, hφ2_eq v ⟨le_trans hu huv, hv⟩]
      refine mvt_lipschitz_Icc hderiv2 (fun t ht => ?_) u v hu huv hv
      have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) ht.1
      have hdt1 : 1 / 2 ≤ (d : ℝ) * t / x := by
        have := ht.1; simp only [M] at this; rw [div_le_iff₀ (by positivity)] at this
        rw [div_le_div_iff₀ (by norm_num) hx0]; linarith
      have hdt2 : (d : ℝ) * t / x ≤ 1 := by
        have := ht.2; simp only [B] at this; rw [le_div_iff₀ hd0] at this
        rw [div_le_one hx0]; linarith
      have hlt_x : t ≤ x := le_trans ht.2 hB_le_x
      have hlog_dt_ge : -Real.log 2 ≤ Real.log ((d : ℝ) * t / x) := by
        rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
      have hlog_dt_le : Real.log ((d : ℝ) * t / x) ≤ 0 := Real.log_nonpos (by positivity) hdt2
      have hlog_t_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith [ht.1, hAM, hA18'])
      have hlog_t_le : Real.log t ≤ Real.log x := Real.log_le_log ht0 hlt_x
      have hsum_nn : 0 ≤ Real.log ((d : ℝ) * t / x) + Real.log t := by linarith
      simp only [φ2']
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
      have h4t : 4 / t ≤ 16 * (d : ℝ) / x := by
        have h4A : 4 / A = 16 * (d : ℝ) / x := by simp only [A]; field_simp [hd0.ne', hx0.ne']; ring
        rw [← h4A]; exact div_le_div_of_nonneg_left (by norm_num) hA0 (le_trans hAM ht.1)
      calc (4 / t) * (Real.log ((d : ℝ) * t / x) + Real.log t)
          ≤ (16 * (d : ℝ) / x) * Real.log x :=
            mul_le_mul h4t (by linarith) hsum_nn (by positivity)
        _ ≤ 32 * (d : ℝ) / x * Real.log x := by
            have h16 : (16 * (d : ℝ) / x) * Real.log x = 16 * ((d : ℝ) / x * Real.log x) := by ring
            have h32 : 32 * (d : ℝ) / x * Real.log x = 32 * ((d : ℝ) / x * Real.log x) := by ring
            rw [h16, h32]; linarith [show 0 ≤ (d : ℝ) / x * Real.log x by positivity]
  have hstep : ∀ j : ℕ, |φ (2 * ((j + 1 : ℕ) : ℝ) + 1) - φ (2 * (j : ℝ) + 1)| ≤ 64 * (d : ℝ) / x * Real.log x := fun j => by
    have h := hlip (2 * (j : ℝ) + 1) (2 * ((j + 1 : ℕ) : ℝ) + 1) (by push_cast; linarith)
    have h2 : (2 * ((j + 1 : ℕ) : ℝ) + 1) - (2 * (j : ℝ) + 1) = 2 := by push_cast; ring
    rw [h2] at h
    linarith [show 32 * (d : ℝ) / x * Real.log x * 2 = 64 * (d : ℝ) / x * Real.log x by ring]
  refine ⟨fun j => by simpa [φ] using hstep j, ?_⟩
  have hanti1 : AntitoneOn φ1' (Icc A M) := by
    have hd1' : ∀ t ∈ Icc A M, HasDerivAt φ1' ((4 / t ^ 2) * (2 - Real.log (4 * ((d : ℝ) * t / x)) - Real.log t)) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hA0 ht.1
      have h4t : HasDerivAt (fun y : ℝ => 4 / y) (-4 / t ^ 2) t := by
        have := (hasDerivAt_inv ht0.ne').const_mul (4 : ℝ)
        refine this.congr_deriv ?_
        field_simp [ht0.ne']
      have hlog_sum : HasDerivAt (fun y : ℝ => Real.log (4 * ((d : ℝ) * y / x)) + Real.log y) (2 / t) t := by
        have hlogA : HasDerivAt (fun y : ℝ => Real.log (4 * ((d : ℝ) * y / x))) (t⁻¹) t := by
          have heq : (fun y : ℝ => Real.log (4 * ((d : ℝ) * y / x))) = fun y => Real.log ((4 * (d : ℝ) / x) * y) := by
            ext y; congr 1; ring
          rw [heq]
          have hmul : HasDerivAt (fun y : ℝ => (4 * (d : ℝ) / x) * y) (4 * (d : ℝ) / x) t := by
            simpa using (hasDerivAt_id t).const_mul (4 * (d : ℝ) / x)
          refine ((Real.hasDerivAt_log (by positivity)).comp t hmul).congr_deriv ?_
          field_simp [ht0.ne', hd0.ne', hx0.ne']
        refine (hlogA.add (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        ring
      have hprod := h4t.mul hlog_sum
      refine hprod.congr_deriv ?_
      field_simp [ht0.ne']
      ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc A M)
      (fun t ht => (hd1' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd1' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht_icc := interior_subset ht
    rw [(hd1' t ht_icc).deriv]
    have ht0 : 0 < t := lt_of_lt_of_le hA0 ht_icc.1
    have hlog_t : 2 < Real.log t := lt_of_lt_of_le two_lt_log_eighteen (Real.log_le_log (by norm_num) (by linarith [ht_icc.1]))
    have hlog_dt : 0 ≤ Real.log (4 * ((d : ℝ) * t / x)) := by
      apply Real.log_nonneg
      have := ht_icc.1; simp only [A] at this; rw [div_le_iff₀ (by positivity)] at this
      rw [show 4 * ((d : ℝ) * t / x) = (4 * (d : ℝ) * t) / x by ring, one_le_div hx0]; linarith
    have hfac : 2 - Real.log (4 * ((d : ℝ) * t / x)) - Real.log t ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
  have hmono2 : MonotoneOn φ2' (Icc M B) := by
    have hd2' : ∀ t ∈ Icc M B, HasDerivAt φ2' ((4 / t ^ 2) * (Real.log ((d : ℝ) * t / x) + Real.log t - 2)) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) ht.1
      have h4t : HasDerivAt (fun y : ℝ => -(4 / y)) (4 / t ^ 2) t := by
        have := ((hasDerivAt_inv ht0.ne').const_mul (4 : ℝ)).neg
        refine this.congr_deriv ?_
        field_simp [ht0.ne']
      have hlog_sum : HasDerivAt (fun y : ℝ => Real.log ((d : ℝ) * y / x) + Real.log y) (2 / t) t := by
        have hlogA : HasDerivAt (fun y : ℝ => Real.log ((d : ℝ) * y / x)) (t⁻¹) t := by
          have heq : (fun y : ℝ => Real.log ((d : ℝ) * y / x)) = fun y => Real.log (((d : ℝ) / x) * y) := by
            ext y; congr 1; ring
          rw [heq]
          have hmul : HasDerivAt (fun y : ℝ => ((d : ℝ) / x) * y) ((d : ℝ) / x) t := by
            simpa using (hasDerivAt_id t).const_mul ((d : ℝ) / x)
          refine ((Real.hasDerivAt_log (by positivity)).comp t hmul).congr_deriv ?_
          field_simp [ht0.ne', hd0.ne', hx0.ne']
        refine (hlogA.add (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        ring
      have hprod := h4t.mul hlog_sum
      refine hprod.congr_deriv ?_
      field_simp [ht0.ne']
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc M B)
      (fun t ht => (hd2' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd2' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht_icc := interior_subset ht
    rw [(hd2' t ht_icc).deriv]
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hA0 hAM) ht_icc.1
    have hM36 : 36 ≤ M := by
      have : M = 2 * A := by simp only [A, M]; field_simp [hd0.ne']; ring
      linarith
    have ht36 : 36 ≤ t := le_trans hM36 ht_icc.1
    have hdt1 : 1 / 2 ≤ (d : ℝ) * t / x := by
      have := ht_icc.1; simp only [M] at this; rw [div_le_iff₀ (by positivity)] at this
      rw [div_le_div_iff₀ (by norm_num) hx0]; linarith
    have hprod_ge : 18 ≤ ((d : ℝ) * t / x) * t := by nlinarith
    have hlog_sum : 2 < Real.log ((d : ℝ) * t / x) + Real.log t := by
      rw [← Real.log_mul (by positivity) ht0.ne']
      exact lt_of_lt_of_le two_lt_log_eighteen (Real.log_le_log (by norm_num) hprod_ge)
    exact mul_nonneg (by positivity) (by linarith)
  have hpw := sum_abs_second_diff_piecewise (a := fun j : ℕ => φ (2 * (j : ℝ) + 1))
    (L := 64 * (d : ℝ) / x * Real.log x) (A := A) (M := M) (B := B) (N := N)
    (by positivity) (fun j => hstep j) hA0.le hAM hMB
    (fun j hj => by
      simp only [φ]
      rw [eta0_eq_zero_of_le_quarter (by
        rw [div_le_div_iff₀ hx0 (by norm_num)]; simp only [A] at hj
        rw [le_div_iff₀ (by positivity)] at hj; linarith), mul_zero])
    (fun j hj => by
      simp only [φ]
      rw [eta0_eq_zero_of_one_le (by
        rw [one_le_div hx0]; simp only [B] at hj
        rw [div_le_iff₀ hd0] at hj; linarith), mul_zero])
    (fun j h1 h2 => by
      have ht2 : (2 * (j : ℝ) + 1) + 4 ≤ M := by push_cast at h2; linarith
      have heq0 : φ (2 * (j : ℝ) + 1) = φ1 (2 * (j : ℝ) + 1) := hφ1_eq _ ⟨h1, by linarith⟩
      have heq1 : φ (2 * ((j + 1 : ℕ) : ℝ) + 1) = φ1 ((2 * (j : ℝ) + 1) + 2) := by
        rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 2 by push_cast; ring]
        exact hφ1_eq _ ⟨by linarith, by linarith⟩
      have heq2 : φ (2 * ((j + 2 : ℕ) : ℝ) + 1) = φ1 ((2 * (j : ℝ) + 1) + 4) := by
        rw [show (2 * ((j + 2 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 4 by push_cast; ring]
        exact hφ1_eq _ ⟨by linarith, ht2⟩
      rw [heq0, heq1, heq2]
      exact second_diff_nonpos_of_antitone_deriv hderiv1 hanti1 h1 ht2)
    (fun j h1 h2 => by
      have ht2 : (2 * (j : ℝ) + 1) + 4 ≤ B := by push_cast at h2; linarith
      have heq0 : φ (2 * (j : ℝ) + 1) = φ2 (2 * (j : ℝ) + 1) := hφ2_eq _ ⟨h1, by linarith⟩
      have heq1 : φ (2 * ((j + 1 : ℕ) : ℝ) + 1) = φ2 ((2 * (j : ℝ) + 1) + 2) := by
        rw [show (2 * ((j + 1 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 2 by push_cast; ring]
        exact hφ2_eq _ ⟨by linarith, by linarith⟩
      have heq2 : φ (2 * ((j + 2 : ℕ) : ℝ) + 1) = φ2 ((2 * (j : ℝ) + 1) + 4) := by
        rw [show (2 * ((j + 2 : ℕ) : ℝ) + 1) = (2 * (j : ℝ) + 1) + 4 by push_cast; ring]
        exact hφ2_eq _ ⟨by linarith, ht2⟩
      rw [heq0, heq1, heq2]
      exact second_diff_nonneg_of_monotone_deriv hderiv2 hmono2 h1 ht2)
  have h1024 : 16 * (64 * (d : ℝ) / x * Real.log x) = 1024 * (d : ℝ) / x * Real.log x := by ring
  rw [h1024] at hpw
  exact hpw

/-! ### Reindexing `fullInnerSupport` and `transferredInnerSupport` onto odd grid `2*j + 1` -/

lemma reindex_fullInnerSupport {x : ℝ} {d : ℕ} (hx : 0 < x) (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊) (hd_odd : d.Coprime 2)
    (h : ℕ → ℂ) (hsupp : ∀ w, eta0 (((d * w : ℕ) : ℝ) / x) = 0 → h w = 0) :
    ∑ w ∈ fullInnerSupport x d, h w = ∑ j ∈ Finset.range (⌊x⌋₊ + 1), h (2 * j + 1) := by
  have hsub : fullInnerSupport x d ⊆ (Finset.range (⌊x⌋₊ + 1)).image (fun j => 2 * j + 1) := by
    intro w hw
    simp only [fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.mem_Ioc,
      Finset.product_eq_sprod, Finset.mem_product, Finset.mem_image, Finset.mem_range] at hw ⊢
    have hw_odd : w % 2 = 1 := (coprime_two_iff_mod_two w).mp hw.2.2.2.2.1
    exact ⟨w / 2, by omega, by omega⟩
  rw [← Finset.sum_image (f := h) (g := fun j => 2 * j + 1) (fun _ _ _ _ heq => by dsimp only at heq; omega)]
  refine Finset.sum_subset hsub fun w hw hnot => ?_
  simp only [Finset.mem_image, Finset.mem_range] at hw
  rcases hw with ⟨j, _, rfl⟩
  apply hsupp
  by_contra hne
  apply hnot
  have hgt : 1 / 4 < ((d * (2 * j + 1) : ℕ) : ℝ) / x := by
    by_contra hle; push Not at hle; exact hne (eta0_eq_zero_of_le_quarter hle)
  have hlt : ((d * (2 * j + 1) : ℕ) : ℝ) / x < 1 := by
    by_contra hge; push Not at hge; exact hne (eta0_eq_zero_of_one_le hge)
  have hdw_gt : x / 4 < ((d * (2 * j + 1) : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hx] at hgt; linarith
  have hdw_lt : ((d * (2 * j + 1) : ℕ) : ℝ) < x := by
    rw [div_lt_one hx] at hlt; exact hlt
  have hdw_le : d * (2 * j + 1) ≤ ⌊x⌋₊ := Nat.le_floor hdw_lt.le
  have hw_le : 2 * j + 1 ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hdw_le
  have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
  simp only [fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.mem_Ioc,
    Finset.product_eq_sprod, Finset.mem_product]
  exact ⟨⟨by omega, hw_le⟩, ⟨⟨⟨by omega, hdx⟩, ⟨by omega, hw_le⟩⟩, hdw_le, hd_odd, hw_odd, hdw_gt, hdw_lt⟩⟩

lemma reindex_transferredInnerSupport {x : ℝ} {d k : ℕ} (hx : 0 < x) (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊)
    (hd_odd : d.Coprime 2) (_hkx : k ≤ ⌊x⌋₊ + 1)
    (h : ℕ → ℂ) (hsupp : ∀ w, eta0 (((d * w : ℕ) : ℝ) / x) = 0 → h w = 0) :
    ∑ w ∈ transferredInnerSupport x (2 * k : ℝ) d, h w =
      ∑ j ∈ Finset.Ico k (⌊x⌋₊ + 1), h (2 * j + 1) := by
  have hfloorV : ⌊(2 * k : ℝ)⌋₊ = 2 * k := by
    rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hsub : transferredInnerSupport x (2 * k : ℝ) d ⊆
      (Finset.Ico k (⌊x⌋₊ + 1)).image (fun j => 2 * j + 1) := by
    intro w hw
    simp only [transferredInnerSupport, fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter,
      Finset.mem_Ioc, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_image, Finset.mem_Ico, hfloorV] at hw ⊢
    have hw_odd : w % 2 = 1 := (coprime_two_iff_mod_two w).mp hw.1.2.2.2.2.1
    exact ⟨w / 2, ⟨by omega, by omega⟩, by omega⟩
  rw [← Finset.sum_image (f := h) (g := fun j => 2 * j + 1) (fun _ _ _ _ heq => by dsimp only at heq; omega)]
  refine Finset.sum_subset hsub fun w hw hnot => ?_
  simp only [Finset.mem_image, Finset.mem_Ico] at hw
  rcases hw with ⟨j, ⟨hjk, _⟩, rfl⟩
  apply hsupp
  by_contra hne
  apply hnot
  have hgt : 1 / 4 < ((d * (2 * j + 1) : ℕ) : ℝ) / x := by
    by_contra hle; push Not at hle; exact hne (eta0_eq_zero_of_le_quarter hle)
  have hlt : ((d * (2 * j + 1) : ℕ) : ℝ) / x < 1 := by
    by_contra hge; push Not at hge; exact hne (eta0_eq_zero_of_one_le hge)
  have hdw_gt : x / 4 < ((d * (2 * j + 1) : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hx] at hgt; linarith
  have hdw_lt : ((d * (2 * j + 1) : ℕ) : ℝ) < x := by
    rw [div_lt_one hx] at hlt; exact hlt
  have hdw_le : d * (2 * j + 1) ≤ ⌊x⌋₊ := Nat.le_floor hdw_lt.le
  have hw_le : 2 * j + 1 ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hdw_le
  have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
  simp only [transferredInnerSupport, fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter,
    Finset.mem_Ioc, Finset.product_eq_sprod, Finset.mem_product, hfloorV]
  exact ⟨⟨⟨by omega, hw_le⟩, ⟨⟨⟨by omega, hdx⟩, ⟨by omega, hw_le⟩⟩, hdw_le, hd_odd, hw_odd, hdw_gt, hdw_lt⟩⟩, by omega⟩

/-! ### Main Part 3 Theorem: bounding `|A T|` from the transfer inequality -/

/-- Smoothed Möbius-character sum `A(T) = ∑' d, μ(d) * χ₄(d) * η₀(d / T)`. -/
noncomputable def A_sum (T : ℝ) : ℝ :=
  ∑' d : ℕ, (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T)

private lemma slabS0_bound_at_quarter {x : ℝ} {d : ℕ}
    (hx0 : 0 < x) (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊) (hd_odd : d.Coprime 2)
    (hA18 : 18 ≤ x / (4 * (d : ℝ))) :
    ‖typeISlabS0 x (1 / 4) d‖ ≤ 128 * (d : ℝ) / x := by
  let N : ℕ := ⌊x⌋₊ + 1
  have hN_gt : x < (N : ℝ) := by simp only [N]; push_cast; exact Nat.lt_floor_add_one x
  unfold typeISlabS0
  rw [reindex_fullInnerSupport hx0 hd1 hdx hd_odd _ (fun w hw => by
    push_cast at hw; simp only [eta0VaughanTest]; split_ifs
    · simp [hw]
    · rfl)]
  let a : ℕ → ℝ := fun j => eta0 ((d : ℝ) * (2 * (j : ℝ) + 1) / x)
  have hsum_eq : ∑ j ∈ Finset.range N, eta0VaughanTest x (1 / 4) (d * (2 * j + 1)) =
      (Complex.I * (chi4 d : ℂ)) * ((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
    simp only [eta0VaughanTest, if_pos hdw_odd, a]
    rw [expCircle_quarter_odd hdw_odd, chi4_mul, chi4_odd_two_mul_add_one]
    push_cast; ring
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hchi1 : |chi4 d| ≤ 1 := abs_chi4_le_one d
  have ha0 : a 0 = 0 := eta0_eq_zero_of_le_quarter (by
    rw [div_le_div_iff₀ hx0 (by norm_num)]
    rw [le_div_iff₀ (by positivity)] at hA18; push_cast; linarith)
  have ha1 : a 1 = 0 := eta0_eq_zero_of_le_quarter (by
    rw [div_le_div_iff₀ hx0 (by norm_num)]
    rw [le_div_iff₀ (by positivity)] at hA18; push_cast; linarith)
  have haN : ∀ j, N ≤ j → a j = 0 := fun j hj => eta0_eq_zero_of_one_le (by
    rw [one_le_div hx0]
    have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hjr : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    nlinarith)
  have halt := alternating_full_second_diff ha0 ha1 haN
  have hdiff_le : |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| ≤
      (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| := by
    have h1 : 4 * |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| =
        |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| := by
      rw [← halt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| ≤
        ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| := by
      calc |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))|
          ≤ ∑ j ∈ Finset.range N, |(-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith
  have hg := (sum_abs_second_diff_g (d := d) (N := N) hx0 (by omega)).2
  calc |chi4 d| * |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j|
      ≤ 1 * |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| := mul_le_mul_of_nonneg_right hchi1 (abs_nonneg _)
    _ = |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| := one_mul _
    _ ≤ (1 / 4 : ℝ) * (512 * (d : ℝ) / x) := by linarith
    _ = 128 * (d : ℝ) / x := by ring

private lemma slabS1_bound_at_quarter {x : ℝ} {d : ℕ}
    (hx1 : 1 ≤ x) (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊) (hd_odd : d.Coprime 2)
    (hA18 : 18 ≤ x / (4 * (d : ℝ))) :
    ‖typeISlabS1 x (1 / 4) d‖ ≤ 256 * (d : ℝ) / x * Real.log x := by
  have hx0 : 0 < x := by linarith
  let N : ℕ := ⌊x⌋₊ + 1
  have hN_gt : x < (N : ℝ) := by simp only [N]; push_cast; exact Nat.lt_floor_add_one x
  unfold typeISlabS1
  rw [reindex_fullInnerSupport hx0 hd1 hdx hd_odd _ (fun w hw => by
    push_cast at hw; simp only [eta0VaughanTest]; split_ifs
    · simp [hw]
    · simp)]
  let a : ℕ → ℝ := fun j => Real.log (2 * (j : ℝ) + 1) * eta0 ((d : ℝ) * (2 * (j : ℝ) + 1) / x)
  have hsum_eq : ∑ j ∈ Finset.range N, ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) * eta0VaughanTest x (1 / 4) (d * (2 * j + 1))) =
      (Complex.I * (chi4 d : ℂ)) * ((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
    simp only [eta0VaughanTest, if_pos hdw_odd, a]
    rw [expCircle_quarter_odd hdw_odd, chi4_mul, chi4_odd_two_mul_add_one]
    push_cast; ring
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hchi1 : |chi4 d| ≤ 1 := abs_chi4_le_one d
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by
    simp only [a]
    rw [eta0_eq_zero_of_le_quarter (by
      rw [div_le_div_iff₀ hx0 (by norm_num)]
      rw [le_div_iff₀ (by positivity)] at hA18; push_cast; linarith), mul_zero]
  have haN : ∀ j, N ≤ j → a j = 0 := fun j hj => by
    simp only [a]
    rw [eta0_eq_zero_of_one_le (by
      rw [one_le_div hx0]
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hjr : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      nlinarith), mul_zero]
  have halt := alternating_full_second_diff ha0 ha1 haN
  have hdiff_le : |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| ≤
      (1 / 4 : ℝ) * ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| := by
    have h1 : 4 * |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| =
        |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| := by
      rw [← halt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| ≤
        ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| := by
      calc |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))|
          ≤ ∑ j ∈ Finset.range N, |(-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith
  have hf := (sum_abs_second_diff_f (d := d) (N := N) hx1 (by omega) hA18).2
  calc |chi4 d| * |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j|
      ≤ 1 * |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| := mul_le_mul_of_nonneg_right hchi1 (abs_nonneg _)
    _ = |∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j| := one_mul _
    _ ≤ (1 / 4 : ℝ) * (1024 * (d : ℝ) / x * Real.log x) := by linarith
    _ = 256 * (d : ℝ) / x * Real.log x := by ring

private lemma slabS3_term_err_at_quarter {T x : ℝ} {d k w0 : ℕ}
    (hx1 : 1 ≤ x) (hx_def : x = T * (w0 : ℝ)) (hw0_def : w0 = 2 * k + 1)
    (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊) (hd_odd : d.Coprime 2)
    (hk_le_N : k ≤ ⌊x⌋₊ + 1) (hA18 : 18 ≤ x / (4 * (d : ℝ))) :
    ‖((μ d : ℂ) * (1 / 2 : ℂ)) * typeISlabK x (1 / 4) (2 * k : ℝ) d -
      ((μ d : ℂ) * (1 / 2 : ℂ)) *
        ((Complex.I * (chi4 d : ℂ)) * (((1 / 2 : ℝ) * (-1 : ℝ) ^ k * (Real.log (w0 : ℝ) * eta0 ((d : ℝ) / T)) : ℝ) : ℂ))‖ ≤
      (160 * Real.log x) * ((d : ℝ) / x) := by
  have hx0 : 0 < x := by linarith
  have hw0_r : (w0 : ℝ) = 2 * (k : ℝ) + 1 := by rw [hw0_def]; push_cast; rfl
  have hw0_pos : (0 : ℝ) < (w0 : ℝ) := by rw [hw0_r]; positivity
  let N : ℕ := ⌊x⌋₊ + 1
  have hN_gt : x < (N : ℝ) := by simp only [N]; push_cast; exact Nat.lt_floor_add_one x
  rw [← mul_sub, norm_mul, norm_mul]
  have hmu1 : ‖(μ d : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_intCast, Real.norm_eq_abs] using abs_moebius_le_one d
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  unfold typeISlabK
  rw [reindex_transferredInnerSupport hx0 hd1 hdx hd_odd hk_le_N _ (fun w hw => by
    push_cast at hw; simp only [eta0VaughanTest]; split_ifs
    · simp [hw]
    · simp)]
  let a : ℕ → ℝ := fun j => Real.log (2 * (j : ℝ) + 1) * eta0 ((d : ℝ) * (2 * (j : ℝ) + 1) / x)
  have hK_eq : ∑ j ∈ Finset.Ico k N, ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) * eta0VaughanTest x (1 / 4) (d * (2 * j + 1))) =
      (Complex.I * (chi4 d : ℂ)) * ((∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
    simp only [eta0VaughanTest, if_pos hdw_odd, a]
    rw [expCircle_quarter_odd hdw_odd, chi4_mul, chi4_odd_two_mul_add_one]
    push_cast; ring
  have hak_eq : a k = Real.log (w0 : ℝ) * eta0 ((d : ℝ) / T) := by
    simp only [a, hx_def]
    have h1 : (2 * (k : ℝ) + 1) = (w0 : ℝ) := hw0_r.symm
    have h2 : (d : ℝ) * (w0 : ℝ) / (T * (w0 : ℝ)) = (d : ℝ) / T :=
      mul_div_mul_right (d : ℝ) T hw0_pos.ne'
    rw [h1, h2]
  rw [hK_eq, ← hak_eq, ← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have haN : ∀ j, N ≤ j → a j = 0 := fun j hj => by
    simp only [a]
    rw [eta0_eq_zero_of_one_le (by
      rw [one_le_div hx0]
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hjr : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      nlinarith), mul_zero]
  have halt := alternating_half_second_diff hk_le_N haN
  have hf := sum_abs_second_diff_f (d := d) (N := N) hx1 (by omega) hA18
  have hdiff_le : |∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j - (1 / 2 : ℝ) * (-1 : ℝ) ^ k * a k| ≤
      320 * (d : ℝ) / x * Real.log x := by
    have h1 : 4 * |∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j - (1 / 2 : ℝ) * (-1 : ℝ) ^ k * a k| =
        |(-1 : ℝ) ^ k * (a k - a (k + 1)) + ∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| := by
      rw [← halt, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : |(-1 : ℝ) ^ k * (a k - a (k + 1))| ≤ 64 * (d : ℝ) / x * Real.log x := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
      exact hf.1 k
    have h3 : |∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| ≤
        1024 * (d : ℝ) / x * Real.log x := by
      have hsub : Finset.Ico k N ⊆ Finset.range N := fun j hj =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      calc |∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))|
          ≤ ∑ j ∈ Finset.Ico k N, |(-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.Ico k N, |a j - 2 * a (j + 1) + a (j + 2)| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ j ∈ Finset.range N, |a j - 2 * a (j + 1) + a (j + 2)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        _ ≤ 1024 * (d : ℝ) / x * Real.log x := hf.2
    have htri := abs_add_le ((-1 : ℝ) ^ k * (a k - a (k + 1)))
      (∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * (a j - 2 * a (j + 1) + a (j + 2)))
    have hnn_dx : 0 ≤ (d : ℝ) / x * Real.log x := mul_nonneg (by positivity) (Real.log_nonneg hx1)
    have h64 : 64 * (d : ℝ) / x * Real.log x = 64 * ((d : ℝ) / x * Real.log x) := by ring
    have h1024 : 1024 * (d : ℝ) / x * Real.log x = 1024 * ((d : ℝ) / x * Real.log x) := by ring
    have h320 : 320 * (d : ℝ) / x * Real.log x = 320 * ((d : ℝ) / x * Real.log x) := by ring
    rw [h64] at h2; rw [h1024] at h3; rw [h320]
    linarith
  have hchi1 : |chi4 d| ≤ 1 := abs_chi4_le_one d
  calc ‖(μ d : ℂ)‖ * (1 / 2 : ℝ) * (|chi4 d| * |∑ j ∈ Finset.Ico k N, (-1 : ℝ) ^ j * a j - (1 / 2 : ℝ) * (-1 : ℝ) ^ k * a k|)
      ≤ 1 * (1 / 2 : ℝ) * (1 * (320 * (d : ℝ) / x * Real.log x)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hmu1 (by norm_num))
          (mul_le_mul hchi1 hdiff_le (abs_nonneg _) zero_le_one)
          (by positivity) (by norm_num)
    _ = (160 * Real.log x) * ((d : ℝ) / x) := by ring

theorem part3_bounds_at_quarter {T : ℝ} (hT : 3000 ≤ T)
    (k w0 : ℕ) (U V x alpha : ℝ)
    (hk_def : k = ⌈T / 30⌉₊) (hw0_def : w0 = 2 * k + 1)
    (hU_def : U = 40) (hV_def : V = (2 * k : ℝ))
    (hx_def : x = T * (w0 : ℝ)) (halpha_def : alpha = 1 / 4) :
    (40 ≤ U ∧ 40 ≤ V ∧ U < x ∧ V < x ∧ U * V ≤ x / 4 ∧ x ≤ U * V ^ 2) ∧
    (0 < Real.log (w0 : ℝ)) ∧
    (∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖ ≤ 85248 * Real.log (w0 : ℝ)) ∧
    (∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ ≤ 28416 * Real.log (w0 : ℝ)) ∧
    ((1 / 4 : ℝ) * Real.log (w0 : ℝ) * |A_sum T| ≤
      ‖typeISlabS3 x alpha U V‖ + 53280 * Real.log (w0 : ℝ)) := by
  have hk_ge_r : T / 30 ≤ (k : ℝ) := by rw [hk_def]; exact Nat.le_ceil (T / 30)
  have hk_lt_r : (k : ℝ) < T / 30 + 1 := by rw [hk_def]; exact Nat.ceil_lt_add_one (by linarith)
  have hk100_r : (100 : ℝ) ≤ (k : ℝ) := by linarith
  have hk100 : 100 ≤ k := by exact_mod_cast hk100_r
  have hT_ge : 29 * (k : ℝ) ≤ T := by linarith
  have hT_le : T ≤ 30 * (k : ℝ) := by linarith
  have hw0_ge : 201 ≤ w0 := by omega
  have hw0_r : (w0 : ℝ) = 2 * (k : ℝ) + 1 := by rw [hw0_def]; push_cast; rfl
  have hx_ge : 603000 ≤ x := by
    have : (201 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast hw0_ge
    rw [hx_def]; nlinarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hparams : 40 ≤ U ∧ 40 ≤ V ∧ U < x ∧ V < x ∧ U * V ≤ x / 4 ∧ x ≤ U * V ^ 2 := by
    refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hV_def]; linarith
    · rw [hU_def]; linarith
    · rw [hV_def, hx_def, hw0_r]; nlinarith
    · rw [hU_def, hV_def, hx_def, hw0_r]; nlinarith
    · rw [hU_def, hV_def, hx_def, hw0_r]; nlinarith
  have hlogw0_pos : 0 < Real.log (w0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w0))
  have hlogx_le : Real.log x ≤ 3 * Real.log (w0 : ℝ) := by
    have hT_lt : T ≤ 15 * (w0 : ℝ) := by rw [hw0_r]; linarith
    have hw0_15 : (15 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast (by omega : 15 ≤ w0)
    have hw0_pos : (0 : ℝ) < (w0 : ℝ) := by linarith
    have hx_le : x ≤ (w0 : ℝ) ^ 3 := by
      calc x = T * (w0 : ℝ) := hx_def
        _ ≤ (15 * (w0 : ℝ)) * (w0 : ℝ) := mul_le_mul_of_nonneg_right hT_lt hw0_pos.le
        _ ≤ (w0 : ℝ) * (w0 : ℝ) * (w0 : ℝ) := by nlinarith
        _ = (w0 : ℝ) ^ 3 := by ring
    have := Real.log_le_log hx0 hx_le
    rw [Real.log_pow] at this
    push_cast at this; exact this
  have hfloorUV : ⌊U * V⌋₊ = 80 * k := by
    rw [show U * V = ((80 * k : ℕ) : ℝ) by rw [hU_def, hV_def]; push_cast; ring, Nat.floor_natCast]
  have hfloorU : ⌊U⌋₊ = 40 := by rw [hU_def]; norm_num
  have hsum_d_div_x : ∑ d ∈ theorem51Divisors U V, (d : ℝ) / x ≤ 111 := by
    have hcard : (theorem51Divisors U V).card ≤ 80 * k := by
      calc (theorem51Divisors U V).card
          ≤ (Finset.Icc 1 (80 * k)).card := by
            rw [theorem51Divisors, hfloorUV]; exact Finset.card_filter_le _ _
        _ = 80 * k := by simp
    have hterm : ∀ d ∈ theorem51Divisors U V, (d : ℝ) / x ≤ (80 * (k : ℝ)) / x := by
      intro d hd
      rw [theorem51Divisors, hfloorUV, Finset.mem_filter, Finset.mem_Icc] at hd
      exact div_le_div_of_nonneg_right (by exact_mod_cast hd.1.2) hx0.le
    calc ∑ d ∈ theorem51Divisors U V, (d : ℝ) / x
        ≤ ∑ _d ∈ theorem51Divisors U V, (80 * (k : ℝ)) / x := Finset.sum_le_sum hterm
      _ = ((theorem51Divisors U V).card : ℝ) * ((80 * (k : ℝ)) / x) := by simp [nsmul_eq_mul]
      _ ≤ (80 * (k : ℝ)) * ((80 * (k : ℝ)) / x) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 111 := by
          rw [mul_div_assoc', div_le_iff₀ hx0]
          have : 58 * (k : ℝ) ^ 2 ≤ x := by rw [hx_def, hw0_r]; nlinarith
          nlinarith
  have hdiv_props : ∀ d ∈ theorem51Divisors U V,
      1 ≤ d ∧ d ≤ 80 * k ∧ d ≤ ⌊x⌋₊ ∧ d.Coprime 2 ∧ 18 ≤ x / (4 * (d : ℝ)) ∧
      Real.log (d : ℝ) ≤ 2 * Real.log (w0 : ℝ) := by
    intro d hd
    rw [theorem51Divisors, hfloorUV, Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1.1
    have hd80 : d ≤ 80 * k := hd.1.2
    have hdx_r : (d : ℝ) ≤ x := by
      have : (d : ℝ) ≤ 80 * (k : ℝ) := by exact_mod_cast hd80
      rw [hx_def, hw0_r]; nlinarith
    have hdx : d ≤ ⌊x⌋₊ := Nat.le_floor hdx_r
    have hd_odd : d.Coprime 2 := hd.2
    have hA18 : 18 ≤ x / (4 * (d : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hd_r : (d : ℝ) ≤ 80 * (k : ℝ) := by exact_mod_cast hd80
      rw [hx_def, hw0_r]; nlinarith
    have hlogd : Real.log (d : ℝ) ≤ 2 * Real.log (w0 : ℝ) := by
      have hd_le_sq : (d : ℝ) ≤ (w0 : ℝ) ^ 2 := by
        have hd_r : (d : ℝ) ≤ 80 * (k : ℝ) := by exact_mod_cast hd80
        rw [hw0_r]; nlinarith
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hd_le_sq
      rw [Real.log_pow] at this
      push_cast at this; exact this
    exact ⟨hd1, hd80, hdx, hd_odd, hA18, hlogd⟩
  have hk_le_N : k ≤ ⌊x⌋₊ + 1 := by
    have hN_gt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one x
    have hk_lt_x : (k : ℝ) < x := by rw [hx_def, hw0_r]; nlinarith
    exact le_of_lt (by exact_mod_cast lt_trans hk_lt_x hN_gt)
  have hS1_sum : ∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖ ≤ 85248 * Real.log (w0 : ℝ) := by
    calc ∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖
        ≤ ∑ d ∈ theorem51Divisors U V, (256 * Real.log x) * ((d : ℝ) / x) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases hdiv_props d hd with ⟨hd1, _, hdx, hd_odd, hA18, _⟩
          have hb := slabS1_bound_at_quarter hx1 hd1 hdx hd_odd hA18
          rw [halpha_def]
          linarith [show 256 * (d : ℝ) / x * Real.log x = (256 * Real.log x) * ((d : ℝ) / x) by ring]
      _ = (256 * Real.log x) * ∑ d ∈ theorem51Divisors U V, (d : ℝ) / x := by rw [Finset.mul_sum]
      _ ≤ (256 * (3 * Real.log (w0 : ℝ))) * 111 :=
          mul_le_mul (by linarith) hsum_d_div_x (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 85248 * Real.log (w0 : ℝ) := by ring
  have hS0_sum : ∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ ≤ 28416 * Real.log (w0 : ℝ) := by
    calc ∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖
        ≤ ∑ d ∈ theorem51Divisors U V, (256 * Real.log (w0 : ℝ)) * ((d : ℝ) / x) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases hdiv_props d hd with ⟨hd1, _, hdx, hd_odd, hA18, hlogd⟩
          have h0 := slabS0_bound_at_quarter hx0 hd1 hdx hd_odd hA18
          rw [halpha_def]
          calc Real.log (d : ℝ) * ‖typeISlabS0 x (1 / 4) d‖
              ≤ (2 * Real.log (w0 : ℝ)) * (128 * (d : ℝ) / x) :=
                mul_le_mul hlogd h0 (norm_nonneg _) (by positivity)
            _ = (256 * Real.log (w0 : ℝ)) * ((d : ℝ) / x) := by ring
      _ = (256 * Real.log (w0 : ℝ)) * ∑ d ∈ theorem51Divisors U V, (d : ℝ) / x := by rw [Finset.mul_sum]
      _ ≤ (256 * Real.log (w0 : ℝ)) * 111 :=
          mul_le_mul_of_nonneg_left hsum_d_div_x (by positivity)
      _ = 28416 * Real.log (w0 : ℝ) := by ring
  have hA_eq : A_sum T =
      ∑ d ∈ (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d),
        (μ d : ℝ) * chi4 d * eta0 ((d : ℝ) / T) := by
    unfold A_sum
    refine tsum_eq_sum fun d hd => ?_
    by_contra hne
    apply hd
    have hchi_ne : chi4 d ≠ 0 := by intro h; apply hne; simp [h]
    have hd_odd : d.Coprime 2 := by
      rw [coprime_two_iff_mod_two]
      unfold chi4 at hchi_ne
      by_contra hmod
      have : d % 2 = 0 := by omega
      simp [this] at hchi_ne
    have heta_ne : eta0 ((d : ℝ) / T) ≠ 0 := by intro h; apply hne; simp [h]
    have hgt : 1 / 4 < (d : ℝ) / T := by
      by_contra hle; push Not at hle; exact heta_ne (eta0_eq_zero_of_le_quarter hle)
    have hlt : (d : ℝ) / T < 1 := by
      by_contra hge; push Not at hge; exact heta_ne (eta0_eq_zero_of_one_le hge)
    have hd_gt : T / 4 < (d : ℝ) := by rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at hgt; linarith
    have hd_lt : (d : ℝ) < T := by rw [div_lt_one (by linarith)] at hlt; exact hlt
    have hd40 : 40 < d := by
      have : (40 : ℝ) < (d : ℝ) := by linarith
      exact_mod_cast this
    have hd80 : d ≤ 80 * k := by
      have : (d : ℝ) ≤ 80 * (k : ℝ) := by linarith
      exact_mod_cast this
    simp only [Finset.mem_filter, theorem51Divisors, hfloorUV, hfloorU, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, hd80⟩, hd_odd⟩, hd40⟩
  let mainTerm : ℂ := (Complex.I / 4) * (((-1 : ℝ) ^ k : ℝ) : ℂ) * (Real.log (w0 : ℝ) : ℂ) * (A_sum T : ℂ)
  have hS3_err : ‖typeISlabS3 x alpha U V - mainTerm‖ ≤ 53280 * Real.log (w0 : ℝ) := by
    have hmain_sum : mainTerm =
        ∑ d ∈ (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d),
          ((μ d : ℂ) * (1 / 2 : ℂ)) *
            ((Complex.I * (chi4 d : ℂ)) * (((1 / 2 : ℝ) * (-1 : ℝ) ^ k * (Real.log (w0 : ℝ) * eta0 ((d : ℝ) / T)) : ℝ) : ℂ)) := by
      simp only [mainTerm, hA_eq, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [typeISlabS3, hmain_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ d ∈ (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d),
            (((μ d : ℂ) * (1 / 2 : ℂ)) * typeISlabK x alpha V d -
              ((μ d : ℂ) * (1 / 2 : ℂ)) *
                ((Complex.I * (chi4 d : ℂ)) * (((1 / 2 : ℝ) * (-1 : ℝ) ^ k * (Real.log (w0 : ℝ) * eta0 ((d : ℝ) / T)) : ℝ) : ℂ)))‖
        ≤ ∑ d ∈ (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d), (160 * Real.log x) * ((d : ℝ) / x) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d hd_f => ?_)
          have hd := (Finset.mem_filter.mp hd_f).1
          rcases hdiv_props d hd with ⟨hd1, _, hdx, hd_odd, hA18, _⟩
          rw [halpha_def, hV_def]
          exact slabS3_term_err_at_quarter hx1 hx_def hw0_def hd1 hdx hd_odd hk_le_N hA18
      _ ≤ ∑ d ∈ theorem51Divisors U V, (160 * Real.log x) * ((d : ℝ) / x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hx1)) (by positivity)
      _ = (160 * Real.log x) * ∑ d ∈ theorem51Divisors U V, (d : ℝ) / x := by rw [Finset.mul_sum]
      _ ≤ (160 * (3 * Real.log (w0 : ℝ))) * 111 :=
          mul_le_mul (by linarith) hsum_d_div_x (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 53280 * Real.log (w0 : ℝ) := by ring
  have hmain_norm : ‖mainTerm‖ = (1 / 4 : ℝ) * Real.log (w0 : ℝ) * |A_sum T| := by
    simp only [mainTerm, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hlogw0_pos]
  have hS3_lower : (1 / 4 : ℝ) * Real.log (w0 : ℝ) * |A_sum T| ≤
      ‖typeISlabS3 x alpha U V‖ + 53280 * Real.log (w0 : ℝ) := by
    rw [← hmain_norm]
    have htri : ‖mainTerm‖ - ‖typeISlabS3 x alpha U V‖ ≤ ‖typeISlabS3 x alpha U V - mainTerm‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le mainTerm (typeISlabS3 x alpha U V)
    linarith
  exact ⟨hparams, hlogw0_pos, hS1_sum, hS0_sum, hS3_lower⟩

end DisproveT51Part3
end Part3

section Part4
open Complex Real Set ArithmeticFunction TaoFivePrimes TaoFivePrimes.TypeIOuterDAssembly DisproveT51Part3
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace DisproveT51Part4

lemma theorem51TypeI_le_slab_sums {x alpha U V : ℝ} (hx0 : 0 < x)
    (hdiv_le : ∀ d ∈ theorem51Divisors U V, d ≤ ⌊x⌋₊)
    (c : ℕ → ℂ) (hc : ∀ d ∈ theorem51Divisors U V, ‖c d‖ ≤ 1) :
    theorem51TypeI x alpha U V c ≤
      (∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖) +
      (∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖) := by
  unfold theorem51TypeI
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_mem := hd
  rw [theorem51Divisors, Finset.mem_filter, Finset.mem_Icc] at hd_mem
  have hd1 : 1 ≤ d := hd_mem.1.1
  have hd_odd : d.Coprime 2 := hd_mem.2
  have hdx : d ≤ ⌊x⌋₊ := hdiv_le d hd
  let N : ℕ := ⌊x⌋₊ + 1
  have hN_gt : x < (N : ℝ) := by simp only [N]; push_cast; exact Nat.lt_floor_add_one x
  have htsum_eq :
      (∑' n : ℤ,
        (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + c d * (Real.log (d : ℝ) : ℂ)) *
          (eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
          expCircle (alpha * (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ))) =
      ∑ j ∈ Finset.range N,
        ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) + c d * (Real.log (d : ℝ) : ℂ)) *
          eta0VaughanTest x alpha (d * (2 * j + 1)) := by
    let S : Finset ℤ := (Finset.range N).image (fun j : ℕ => (j : ℤ))
    have hzero : ∀ n : ℤ, n ∉ S →
        (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + c d * (Real.log (d : ℝ) : ℂ)) *
          (eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
          expCircle (alpha * (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ)) = 0 := by
      intro n hn
      have heta : eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) = 0 := by
        by_cases hneg : n < 0
        · apply eta0_eq_zero_of_le_quarter
          have h2n : ((2 * n + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≤ 0)
          have hdn : (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) h2n
          have hdiv : (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hdn hx0.le
          linarith
        · push Not at hneg
          have hge : (N : ℤ) ≤ n := by
            by_contra hlt; push Not at hlt
            apply hn
            simp only [S, Finset.mem_image, Finset.mem_range]
            exact ⟨n.toNat, by omega, Int.toNat_of_nonneg hneg⟩
          apply eta0_eq_zero_of_one_le
          rw [one_le_div hx0]
          have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hnr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
          have h2n : ((2 * n + 1 : ℤ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
          rw [h2n]
          nlinarith
      rw [heta]; simp
    rw [tsum_eq_sum (s := S) hzero]
    simp only [S]
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
    simp only [eta0VaughanTest, if_pos hdw_odd]
    have hcast : ((2 * (j : ℤ) + 1 : ℤ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hmul1 : (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x = (((d * (2 * j + 1) : ℕ) : ℝ) / x) := by push_cast; ring
    have hmul2 : alpha * (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) = alpha * ((d * (2 * j + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hmul1, hmul2]
    ring
  rw [htsum_eq]
  have hsplit :
      (∑ j ∈ Finset.range N,
        ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) + c d * (Real.log (d : ℝ) : ℂ)) *
          eta0VaughanTest x alpha (d * (2 * j + 1))) =
      typeISlabS1 x alpha d + (c d * (Real.log (d : ℝ) : ℂ)) * typeISlabS0 x alpha d := by
    have h1 :
        (∑ j ∈ Finset.range N,
          ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) + c d * (Real.log (d : ℝ) : ℂ)) *
            eta0VaughanTest x alpha (d * (2 * j + 1))) =
        (∑ j ∈ Finset.range N, (Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) * eta0VaughanTest x alpha (d * (2 * j + 1))) +
        (c d * (Real.log (d : ℝ) : ℂ)) * (∑ j ∈ Finset.range N, eta0VaughanTest x alpha (d * (2 * j + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hS1 : typeISlabS1 x alpha d =
        ∑ j ∈ Finset.range N, (Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) * eta0VaughanTest x alpha (d * (2 * j + 1)) := by
      unfold typeISlabS1
      exact reindex_fullInnerSupport hx0 hd1 hdx hd_odd _ (fun w hw => by
        push_cast at hw; simp only [eta0VaughanTest]; split_ifs
        · simp [hw]
        · simp)
    have hS0 : typeISlabS0 x alpha d =
        ∑ j ∈ Finset.range N, eta0VaughanTest x alpha (d * (2 * j + 1)) := by
      unfold typeISlabS0
      exact reindex_fullInnerSupport hx0 hd1 hdx hd_odd _ (fun w hw => by
        push_cast at hw; simp only [eta0VaughanTest]; split_ifs
        · simp [hw]
        · rfl)
    rw [hS1, hS0]
  rw [hsplit]
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  calc ‖typeISlabS1 x alpha d + (c d * (Real.log (d : ℝ) : ℂ)) * typeISlabS0 x alpha d‖
      ≤ ‖typeISlabS1 x alpha d‖ + ‖(c d * (Real.log (d : ℝ) : ℂ)) * typeISlabS0 x alpha d‖ :=
        norm_add_le _ _
    _ = ‖typeISlabS1 x alpha d‖ + ‖c d‖ * Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogd_nn]
    _ ≤ ‖typeISlabS1 x alpha d‖ + 1 * Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ := by
        gcongr; exact hc d hd
    _ = ‖typeISlabS1 x alpha d‖ + Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ := by ring

lemma arithmeticWeightedSum_mul_eq_openOddPairs {x alpha : ℝ} (hx0 : 0 < x)
    (A B : ArithmeticFunction ℝ) :
    arithmeticWeightedSum (Finset.range (⌊x⌋₊ + 1)) (A * B) (eta0VaughanTest x alpha) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, (A d : ℂ) *
        ∑ w ∈ fullInnerSupport x d, (B w : ℂ) * eta0VaughanTest x alpha (d * w) := by
  let F : ℕ × ℕ → ℂ := fun p => (A p.1 : ℂ) * (B p.2 : ℂ) * eta0VaughanTest x alpha (p.1 * p.2)
  have hRHS :
      (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, (A d : ℂ) *
        ∑ w ∈ fullInnerSupport x d, (B w : ℂ) * eta0VaughanTest x alpha (d * w)) =
      ∑ p ∈ eta0VaughanOpenOddPairs x, F p := by
    rw [eta0VaughanOpenOddPairs, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, fullInnerSupport, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hiff : (d, w) ∈ eta0VaughanOpenOddPairs x ↔
        (d * w ≤ ⌊x⌋₊ ∧ d.Coprime 2 ∧ w.Coprime 2 ∧
          x / 4 < ((d * w : ℕ) : ℝ) ∧ ((d * w : ℕ) : ℝ) < x) := by
      simp only [eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.product_eq_sprod,
        Finset.mem_product, hd, hw, true_and]
    simp only [hiff]
    split_ifs
    · simp only [F]; ring
    · simp
  rw [hRHS]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
    (t := Finset.range (⌊x⌋₊ + 1)) (by
      intro p hp
      simp only [eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega)]
  unfold arithmeticWeightedSum
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_le : n ≤ ⌊x⌋₊ := by rw [Finset.mem_range] at hn; omega
  rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
  have heq_inner :
      (∑ p ∈ n.divisorsAntidiagonal, ((A p.1 * B p.2 : ℝ) : ℂ) * eta0VaughanTest x alpha n) =
      ∑ p ∈ n.divisorsAntidiagonal, F p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    simp only [F, hmul, Complex.ofReal_mul]
  rw [heq_inner]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, eta0VaughanOpenOddPairs, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_Ioc] at hp
    have hn0 : n ≠ 0 := by
      rcases hp with ⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, hmul⟩
      have : 0 < p.1 * p.2 := Nat.mul_pos h1 h2
      omega
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hp.2, hn0⟩
  · intro p hp hnot
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hmul, hn0⟩
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hmul, h, zero_mul])
    have hp2_pos : 0 < p.2 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hmul, h, mul_zero])
    have hp1_le : p.1 ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right _ hp2_pos) (hmul.le.trans hn_le)
    have hp2_le : p.2 ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left _ hp1_pos) (hmul.le.trans hn_le)
    have hnot_open : p ∉ eta0VaughanOpenOddPairs x := fun h => hnot (Finset.mem_filter.mpr ⟨h, hmul⟩)
    simp only [eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_Ioc] at hnot_open
    have hfail : ¬ (p.1.Coprime 2 ∧ p.2.Coprime 2 ∧
        x / 4 < ((p.1 * p.2 : ℕ) : ℝ) ∧ ((p.1 * p.2 : ℕ) : ℝ) < x) := fun h =>
      hnot_open ⟨⟨⟨hp1_pos, hp1_le⟩, ⟨hp2_pos, hp2_le⟩⟩, hmul.le.trans hn_le, h⟩
    have htest0 : eta0VaughanTest x alpha (p.1 * p.2) = 0 := by
      by_cases hcop : p.1.Coprime 2 ∧ p.2.Coprime 2
      · by_cases hgt : x / 4 < ((p.1 * p.2 : ℕ) : ℝ)
        · have hge : x ≤ ((p.1 * p.2 : ℕ) : ℝ) := by
            by_contra hlt; push Not at hlt; exact hfail ⟨hcop.1, hcop.2, hgt, hlt⟩
          have heta : eta0 (((p.1 * p.2 : ℕ) : ℝ) / x) = 0 :=
            eta0_eq_zero_of_one_le (by rw [one_le_div hx0]; exact hge)
          simp only [eta0VaughanTest]; split_ifs
          · push_cast at heta ⊢; simp [heta]
          · rfl
        · push Not at hgt
          have heta : eta0 (((p.1 * p.2 : ℕ) : ℝ) / x) = 0 :=
            eta0_eq_zero_of_le_quarter (by rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith)
          simp only [eta0VaughanTest]; split_ifs
          · push_cast at heta ⊢; simp [heta]
          · rfl
      · have hncop : ¬ (p.1 * p.2).Coprime 2 := by
          rw [Nat.coprime_mul_iff_left]; exact hcop
        simp [eta0VaughanTest, hncop]
    simp [F, htest0]

lemma abs_vaughanTypeICorrectionCoefficient_le_log (U V d : ℕ) :
    |vaughanTypeICorrectionCoefficient U V d| ≤ Real.log (d : ℝ) := by
  unfold vaughanTypeICorrectionCoefficient
  rw [ArithmeticFunction.mul_apply]
  calc |∑ p ∈ d.divisorsAntidiagonal,
          arithmeticRestrictLE U (μ : ArithmeticFunction ℝ) p.1 *
            arithmeticRestrictLE V ArithmeticFunction.vonMangoldt p.2|
      ≤ ∑ p ∈ d.divisorsAntidiagonal,
          |arithmeticRestrictLE U (μ : ArithmeticFunction ℝ) p.1 *
            arithmeticRestrictLE V ArithmeticFunction.vonMangoldt p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ d.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        have h1 : |arithmeticRestrictLE U (μ : ArithmeticFunction ℝ) p.1| ≤ 1 := by
          simp only [arithmeticRestrictLE, ArithmeticFunction.coe_mk]
          split_ifs
          · exact abs_moebius_le_one p.1
          · norm_num
        have h2 : |arithmeticRestrictLE V ArithmeticFunction.vonMangoldt p.2| ≤
            ArithmeticFunction.vonMangoldt p.2 := by
          simp only [arithmeticRestrictLE, ArithmeticFunction.coe_mk]
          split_ifs
          · exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          · simp only [abs_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
        calc |arithmeticRestrictLE U (μ : ArithmeticFunction ℝ) p.1| *
              |arithmeticRestrictLE V ArithmeticFunction.vonMangoldt p.2|
            ≤ 1 * ArithmeticFunction.vonMangoldt p.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = ArithmeticFunction.vonMangoldt p.2 := one_mul _
    _ = ∑ i ∈ d.divisors, ArithmeticFunction.vonMangoldt i :=
        Nat.sum_divisorsAntidiagonal' (f := fun _ y => ArithmeticFunction.vonMangoldt y)
    _ = Real.log (d : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma eta0VaughanTypeISum_decomp_bounds {T : ℝ} (hT : 3000 ≤ T)
    (k w0 : ℕ) (U V x alpha : ℝ)
    (hk_def : k = ⌈T / 30⌉₊) (hw0_def : w0 = 2 * k + 1)
    (hU_def : U = 40) (hV_def : V = (2 * k : ℝ))
    (hx_def : x = T * (w0 : ℝ)) :
    (∀ d ∈ theorem51Divisors U V, d ≤ ⌊x⌋₊) ∧
    ‖typeISlabS3 x alpha U V‖ ≤
      ‖eta0VaughanTypeISum x alpha U V‖ +
      (∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖) +
      (∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖) := by
  have hk_ge_r : T / 30 ≤ (k : ℝ) := by rw [hk_def]; exact Nat.le_ceil (T / 30)
  have hk_lt_r : (k : ℝ) < T / 30 + 1 := by rw [hk_def]; exact Nat.ceil_lt_add_one (by linarith)
  have hk100_r : (100 : ℝ) ≤ (k : ℝ) := by linarith
  have hk100 : 100 ≤ k := by exact_mod_cast hk100_r
  have hT_ge : 29 * (k : ℝ) ≤ T := by linarith
  have hT_le : T ≤ 30 * (k : ℝ) := by linarith
  have hw0_r : (w0 : ℝ) = 2 * (k : ℝ) + 1 := by rw [hw0_def]; push_cast; rfl
  have hx0 : 0 < x := by rw [hx_def, hw0_r]; nlinarith
  have hfloorUV : ⌊U * V⌋₊ = 80 * k := by
    rw [show U * V = ((80 * k : ℕ) : ℝ) by rw [hU_def, hV_def]; push_cast; ring, Nat.floor_natCast]
  have hfloorU : ⌊U⌋₊ = 40 := by rw [hU_def]; norm_num
  have hfloorV : ⌊V⌋₊ = 2 * k := by
    rw [show V = ((2 * k : ℕ) : ℝ) by rw [hV_def]; push_cast; rfl, Nat.floor_natCast]
  have h80_le_x : 80 * k ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    have : ((80 * k : ℕ) : ℝ) = 80 * (k : ℝ) := by push_cast; ring
    rw [this, hx_def, hw0_r]; nlinarith
  have hdiv_sub : theorem51Divisors U V ⊆ Finset.Ioc 0 ⌊x⌋₊ := by
    intro d hd
    rw [theorem51Divisors, hfloorUV, Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_Ioc]
    omega
  have hdiv_le : ∀ d ∈ theorem51Divisors U V, d ≤ ⌊x⌋₊ := fun d hd =>
    (Finset.mem_Ioc.mp (hdiv_sub hd)).2
  refine ⟨hdiv_le, ?_⟩
  let A1 : ArithmeticFunction ℝ := arithmeticRestrictLE ⌊U⌋₊ (μ : ArithmeticFunction ℝ)
  let A2 : ArithmeticFunction ℝ := vaughanTypeICorrectionCoefficient ⌊U⌋₊ ⌊V⌋₊
  let A3 : ArithmeticFunction ℝ := arithmeticRestrictGT ⌊U⌋₊ (μ : ArithmeticFunction ℝ)
  let T1 : ℂ := arithmeticWeightedSum (Finset.range (⌊x⌋₊ + 1)) (A1 * ArithmeticFunction.log) (eta0VaughanTest x alpha)
  let T2 : ℂ := arithmeticWeightedSum (Finset.range (⌊x⌋₊ + 1)) (A2 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (eta0VaughanTest x alpha)
  let T3 : ℂ := arithmeticWeightedSum (Finset.range (⌊x⌋₊ + 1)) (A3 * vaughanTruncatedHalfLog ⌊V⌋₊) (eta0VaughanTest x alpha)
  have hdecomp : eta0VaughanTypeISum x alpha U V = T1 - T2 + T3 := by
    unfold eta0VaughanTypeISum arithmeticWeightedSum
    simp only [T1, T2, T3, A1, A2, A3, arithmeticWeightedSum, vaughanTypeIPart,
      vaughanTypeICorrectionCoefficient]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hsub : ∀ f g : ArithmeticFunction ℝ, (f - g) n = f n - g n := fun _ _ => rfl
    simp only [ArithmeticFunction.add_apply, hsub]
    push_cast; ring
  have hT1_norm : ‖T1‖ ≤ ∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖ := by
    have hT1_eq : T1 = ∑ d ∈ theorem51Divisors U V, (A1 d : ℂ) * typeISlabS1 x alpha d := by
      simp only [T1]
      rw [arithmeticWeightedSum_mul_eq_openOddPairs hx0]
      have hinner : ∀ d, (∑ w ∈ fullInnerSupport x d,
            ((ArithmeticFunction.log w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w)) =
          typeISlabS1 x alpha d := fun d => by
        unfold typeISlabS1
        refine Finset.sum_congr rfl fun w _ => by rw [ArithmeticFunction.log_apply]
      simp_rw [hinner]
      refine (Finset.sum_subset hdiv_sub fun d hd hnot => ?_).symm
      rw [Finset.mem_Ioc] at hd
      by_cases hodd : d.Coprime 2
      · have hgt : 80 * k < d := by
          by_contra hle; push Not at hle
          apply hnot
          rw [theorem51Divisors, hfloorUV, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hle⟩, hodd⟩
        have hA0 : A1 d = 0 := by
          simp only [A1, arithmeticRestrictLE, ArithmeticFunction.coe_mk, hfloorU]
          rw [if_neg (by omega)]
        simp [hA0]
      · have hempty : fullInnerSupport x d = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter] at hw
          exact hodd hw.2.2.2.1
        simp [typeISlabS1, hempty]
    rw [hT1_eq]
    calc ‖∑ d ∈ theorem51Divisors U V, (A1 d : ℂ) * typeISlabS1 x alpha d‖
        ≤ ∑ d ∈ theorem51Divisors U V, ‖(A1 d : ℂ) * typeISlabS1 x alpha d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖ := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hA1 : |A1 d| ≤ 1 := by
            simp only [A1, arithmeticRestrictLE, ArithmeticFunction.coe_mk]
            split_ifs
            · exact abs_moebius_le_one d
            · norm_num
          calc |A1 d| * ‖typeISlabS1 x alpha d‖
              ≤ 1 * ‖typeISlabS1 x alpha d‖ := mul_le_mul_of_nonneg_right hA1 (norm_nonneg _)
            _ = ‖typeISlabS1 x alpha d‖ := one_mul _
  have hT2_norm : ‖T2‖ ≤ ∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ := by
    have hT2_eq : T2 = ∑ d ∈ theorem51Divisors U V, (A2 d : ℂ) * typeISlabS0 x alpha d := by
      simp only [T2]
      rw [arithmeticWeightedSum_mul_eq_openOddPairs hx0]
      have hinner : ∀ d, (∑ w ∈ fullInnerSupport x d,
            (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w)) =
          typeISlabS0 x alpha d := fun d => by
        unfold typeISlabS0
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw0 : w ≠ 0 := by
          simp only [fullInnerSupport, Finset.mem_filter, Finset.mem_Ioc] at hw
          omega
        simp [ArithmeticFunction.zeta_apply, hw0]
      simp_rw [hinner]
      refine (Finset.sum_subset hdiv_sub fun d hd hnot => ?_).symm
      rw [Finset.mem_Ioc] at hd
      by_cases hodd : d.Coprime 2
      · have hgt : 80 * k < d := by
          by_contra hle; push Not at hle
          apply hnot
          rw [theorem51Divisors, hfloorUV, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, hle⟩, hodd⟩
        have hA0 : A2 d = 0 := by
          simp only [A2, vaughanTypeICorrectionCoefficient, ArithmeticFunction.mul_apply]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hmul : p.1 * p.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
          simp only [arithmeticRestrictLE, ArithmeticFunction.coe_mk, hfloorU, hfloorV]
          by_cases h1 : p.1 ≤ 40
          · have h2 : ¬ (p.2 ≤ 2 * k) := by
              intro hle2
              have : p.1 * p.2 ≤ 40 * (2 * k) := Nat.mul_le_mul h1 hle2
              omega
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        simp [hA0]
      · have hempty : fullInnerSupport x d = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter] at hw
          exact hodd hw.2.2.2.1
        simp [typeISlabS0, hempty]
    rw [hT2_eq]
    calc ‖∑ d ∈ theorem51Divisors U V, (A2 d : ℂ) * typeISlabS0 x alpha d‖
        ≤ ∑ d ∈ theorem51Divisors U V, ‖(A2 d : ℂ) * typeISlabS0 x alpha d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖ := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_vaughanTypeICorrectionCoefficient_le_log _ _ _) (norm_nonneg _)
  have hT3_eq : T3 = typeISlabS3 x alpha U V := by
    simp only [T3]
    rw [arithmeticWeightedSum_mul_eq_openOddPairs hx0]
    have hinner : ∀ d, (∑ w ∈ fullInnerSupport x d,
          ((vaughanTruncatedHalfLog ⌊V⌋₊ w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w)) =
        (1 / 2 : ℂ) * typeISlabK x alpha V d := fun d => by
      unfold typeISlabK transferredInnerSupport
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [vaughanTruncatedHalfLog, arithmeticRestrictGT, vaughanHalfLog, ArithmeticFunction.coe_mk]
      split_ifs
      · push_cast; ring
      · simp
    simp_rw [hinner]
    unfold typeISlabS3
    have hsub3 : (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d) ⊆ Finset.Ioc 0 ⌊x⌋₊ :=
      fun d hd => hdiv_sub (Finset.mem_filter.mp hd).1
    have hterm_eq : ∀ d ∈ (theorem51Divisors U V).filter (fun d => ⌊U⌋₊ < d),
        ((μ d : ℂ) * (1 / 2 : ℂ)) * typeISlabK x alpha V d =
          (A3 d : ℂ) * ((1 / 2 : ℂ) * typeISlabK x alpha V d) := by
      intro d hd
      have hgt : ⌊U⌋₊ < d := (Finset.mem_filter.mp hd).2
      simp only [A3, arithmeticRestrictGT, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply, if_pos hgt]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm_eq]
    refine (Finset.sum_subset hsub3 fun d hd hnot => ?_).symm
    rw [Finset.mem_Ioc] at hd
    by_cases hgtU : ⌊U⌋₊ < d
    · by_cases hodd : d.Coprime 2
      · have hgt80 : 80 * k < d := by
          by_contra hle; push Not at hle
          apply hnot
          rw [Finset.mem_filter, theorem51Divisors, hfloorUV, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨⟨by omega, hle⟩, hodd⟩, hgtU⟩
        have hempty : transferredInnerSupport x V d = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [transferredInnerSupport, fullInnerSupport, eta0VaughanOpenOddPairs,
            Finset.mem_filter, hfloorV] at hw
          have hdw_lt : ((d * w : ℕ) : ℝ) < x := hw.1.2.2.2.2.2.2
          have hw_ge : w0 ≤ w := by omega
          have hd_ge : (80 * (k : ℝ)) < (d : ℝ) := by exact_mod_cast hgt80
          have hw_ge_r : (w0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge
          have hdw_cast : ((d * w : ℕ) : ℝ) = (d : ℝ) * (w : ℝ) := by push_cast; ring
          rw [hdw_cast, hx_def] at hdw_lt
          have hw0_pos : (0 : ℝ) < (w0 : ℝ) := by rw [hw0_r]; positivity
          nlinarith
        simp [typeISlabK, hempty]
      · have hempty : transferredInnerSupport x V d = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [transferredInnerSupport, fullInnerSupport, eta0VaughanOpenOddPairs,
            Finset.mem_filter] at hw
          exact hodd hw.1.2.2.2.1
        simp [typeISlabK, hempty]
    · have hA0 : A3 d = 0 := by
        simp only [A3, arithmeticRestrictGT, ArithmeticFunction.coe_mk, if_neg hgtU]
      simp [hA0]
  have hS3_eq : typeISlabS3 x alpha U V = eta0VaughanTypeISum x alpha U V - T1 + T2 := by
    rw [hdecomp, ← hT3_eq]; ring
  rw [hS3_eq]
  calc ‖eta0VaughanTypeISum x alpha U V - T1 + T2‖
      ≤ ‖eta0VaughanTypeISum x alpha U V - T1‖ + ‖T2‖ := norm_add_le _ _
    _ ≤ (‖eta0VaughanTypeISum x alpha U V‖ + ‖T1‖) + ‖T2‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖eta0VaughanTypeISum x alpha U V‖ +
          (∑ d ∈ theorem51Divisors U V, ‖typeISlabS1 x alpha d‖) +
          (∑ d ∈ theorem51Divisors U V, Real.log (d : ℝ) * ‖typeISlabS0 x alpha d‖) := by
        linarith [hT1_norm, hT2_norm]

end DisproveT51Part4
end Part4

theorem solution :
    ¬ (∀ (x alpha U V : ℝ), 40 ≤ U → 40 ≤ V → U < x → V < x →
        U * V ≤ x / 4 → x ≤ U * V ^ 2 →
        (TaoFivePrimes.smoothedExpSum TaoFivePrimes.eta0 2 x alpha =
          TaoFivePrimes.eta0VaughanTypeISum x alpha U V +
          ∑' d : ℕ, ∑' w : ℕ,
            (if U < (d : ℝ) ∧ V < (w : ℝ) ∧ d.Coprime 2 ∧ w.Coprime 2 then
              (ArithmeticFunction.moebius d : ℂ) * (TaoFivePrimes.theorem51Centered V w : ℂ) *
                TaoFivePrimes.expCircle (alpha * d * w) * (TaoFivePrimes.eta0 ((d : ℝ) * w / x) : ℂ)
            else 0)) ∧
        (∃ c : ℕ → ℂ,
          (∀ d ∈ TaoFivePrimes.theorem51Divisors U V, ‖c d‖ ≤ 1) ∧
          ‖TaoFivePrimes.eta0VaughanTypeISum x alpha U V‖ ≤
            TaoFivePrimes.theorem51TypeI x alpha U V c)) := by
  intro hclaim
  apply DisproveT51Part2.unbounded_moebius_chi4_eta0 DisproveT51Part1.exists_zero_sinZeta_quarter
  refine ⟨1122432, fun T hT => ?_⟩
  let k : ℕ := ⌈T / 30⌉₊
  let w0 : ℕ := 2 * k + 1
  let U : ℝ := 40
  let V : ℝ := (2 * k : ℝ)
  let x : ℝ := T * (w0 : ℝ)
  let alpha : ℝ := 1 / 4
  rcases DisproveT51Part3.part3_bounds_at_quarter hT k w0 U V x alpha rfl rfl rfl rfl rfl rfl with
    ⟨⟨hU, hV, hUx, hVx, hUVx, hUV2⟩, hlogw0, hS1_sum, hS0_sum, hS3_lower⟩
  rcases (hclaim x alpha U V hU hV hUx hVx hUVx hUV2).2 with ⟨c, hc, hbound⟩
  rcases DisproveT51Part4.eta0VaughanTypeISum_decomp_bounds hT k w0 U V x alpha rfl rfl rfl rfl rfl with
    ⟨hdiv_le, hS3_le⟩
  have hx0 : 0 < x := by linarith
  have hT51_le := DisproveT51Part4.theorem51TypeI_le_slab_sums (alpha := alpha) hx0 hdiv_le c hc
  have hA_eq : DisproveT51Part2.A T = DisproveT51Part3.A_sum T := rfl
  rw [hA_eq]
  have hmul : (1 / 4 : ℝ) * Real.log (w0 : ℝ) * |DisproveT51Part3.A_sum T| ≤
      (1 / 4 : ℝ) * Real.log (w0 : ℝ) * 1122432 := by
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)
