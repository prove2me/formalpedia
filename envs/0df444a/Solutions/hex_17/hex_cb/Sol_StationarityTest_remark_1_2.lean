-- Prove2me | solution 1 for StationarityTest.remark_1_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:59:18.42259+00:00
-- url     : https://prove2.me/submissions/ab3afedc-7794-4a59-b6e0-50b28f85398a

import Definitions.hex_fb.hex_88.Def_StationarityTest_Lindbladian

set_option autoImplicit false

section SinhPart

open MeasureTheory Set Filter Topology

namespace W54

/-- coth partial fractions: for real `y ≠ 0`,
`Σ_{n≥0} 2y/(y²+(n+1)²) = π coth(πy) - 1/y`. -/
lemma hasSum_coth (y : ℝ) (hy : y ≠ 0) :
    HasSum (fun n : ℕ => 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2))
      (Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y) := by
  have hx : (Complex.I * y) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨m, hm⟩
    have := congrArg Complex.im hm
    simp at this
    exact hy this.symm
  have key : HasSum (fun n => cotTerm (Complex.I * y) n)
      (Real.pi * Complex.cot (Real.pi * (Complex.I * y)) - 1 / (Complex.I * y)) := by
    rw [cot_series_rep' hx]
    exact (summable_cotTerm hx).hasSum
  have key2 := key.mul_left Complex.I
  have hsh : Real.sinh (Real.pi * y) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]
    exact mul_ne_zero Real.pi_ne_zero hy
  have hshC : Complex.sinh ((Real.pi * y : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]; exact_mod_cast hsh
  have e_terms : ∀ n : ℕ, Complex.I * cotTerm (Complex.I * y) n =
      ((2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    simp only [cotTerm]
    have h1 : (Complex.I * y - ((n : ℂ) + 1)) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hy this
    have h2 : (Complex.I * y + ((n : ℂ) + 1)) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      exact hy this
    have h3 : ((y : ℂ) ^ 2 + ((n : ℂ) + 1) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < y ^ 2 + ((n : ℝ) + 1) ^ 2 := by positivity
      exact_mod_cast this.ne'
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have e_sum : Complex.I * (Real.pi * Complex.cot (Real.pi * (Complex.I * y)) - 1 / (Complex.I * y))
      = ((Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y : ℝ) : ℂ) := by
    have e1 : (Real.pi : ℂ) * (Complex.I * y) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I]
    have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    rw [← Complex.ofReal_sinh] at hshC
    have hshC' : ((Real.sinh (Real.pi * y) : ℝ) : ℂ) ≠ 0 := hshC
    push_cast
    field_simp
  rw [← Complex.hasSum_ofReal, ← e_sum]
  exact key2.congr_fun (fun n => (e_terms n).symm)

/-- `tanh u = 2 coth (2u) - coth u` for `u ≠ 0`. -/
lemma tanh_eq_two_coth (u : ℝ) (hu : u ≠ 0) :
    Real.tanh u = 2 * (Real.cosh (2 * u) / Real.sinh (2 * u)) - Real.cosh u / Real.sinh u := by
  have hs : Real.sinh u ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact hu
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_two_mul, Real.sinh_two_mul]
  field_simp
  ring

/-- tanh partial fractions: `Σ_{k≥0} 4y/(y²+(2k+1)²) = π tanh(πy/2)`. -/
lemma hasSum_tanh (y : ℝ) :
    HasSum (fun k : ℕ => 4 * y / (y ^ 2 + (2 * (k : ℝ) + 1) ^ 2))
      (Real.pi * Real.tanh (Real.pi * y / 2)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [mul_zero, zero_div, Real.tanh_zero]
    exact hasSum_zero
  have hy2 : y / 2 ≠ 0 := div_ne_zero hy two_ne_zero
  -- the full series `f n = 4y/(y²+(n+1)²)`
  have hf := (hasSum_coth y hy).mul_left 2
  have hodd := hasSum_coth (y / 2) hy2
  have hs : Summable (fun k : ℕ => 4 * y / (y ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) := by
    have := hf.summable.comp_injective (i := fun k : ℕ => 2 * k)
      (fun a b h => by simpa using h)
    refine this.congr (fun k => ?_)
    simp only [Function.comp]
    push_cast
    field_simp
    ring
  have hev := hs.hasSum
  have hall := HasSum.even_add_odd (f := fun n : ℕ => 2 * (2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2)))
    (m := ∑' k : ℕ, 4 * y / (y ^ 2 + (2 * (k : ℝ) + 1) ^ 2))
    (m' := Real.pi * (Real.cosh (Real.pi * (y / 2)) / Real.sinh (Real.pi * (y / 2))) - 1 / (y / 2))
    (by
      refine hev.congr_fun (fun k => ?_)
      push_cast
      field_simp
      ring)
    (by
      refine hodd.congr_fun (fun k => ?_)
      push_cast
      field_simp
      ring)
  have huniq := hf.unique hall
  rw [hs.hasSum_iff]
  have e : Real.pi * Real.tanh (Real.pi * y / 2) =
      2 * (Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) - 1 / y) -
      (Real.pi * (Real.cosh (Real.pi * (y / 2)) / Real.sinh (Real.pi * (y / 2))) - 1 / (y / 2)) := by
    rw [tanh_eq_two_coth (Real.pi * y / 2) (by positivity)]
    have : 2 * (Real.pi * y / 2) = Real.pi * y := by ring
    rw [this]
    have : Real.pi * (y / 2) = Real.pi * y / 2 := by ring
    rw [this]
    field_simp
    ring
  rw [e, huniq]
  ring

/-- `∫_{t>0} sin(νt) e^{-λt} dt = ν/(ν²+λ²)` -/
lemma sin_mul_exp_Ioi (ν l : ℝ) (hl : 0 < l) :
    IntegrableOn (fun t : ℝ => Real.sin (ν * t) * Real.exp (-(l * t))) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.sin (ν * t) * Real.exp (-(l * t)) = ν / (ν ^ 2 + l ^ 2) := by
  set a : ℂ := -(l : ℂ) + ν * Complex.I with ha
  have hre : a.re < 0 := by simp [ha, hl]
  have hint := integrableOn_exp_mul_complex_Ioi hre 0
  have hval := integral_exp_mul_complex_Ioi hre 0
  have hpt : ∀ t : ℝ, Real.sin (ν * t) * Real.exp (-(l * t)) =
      RCLike.im (Complex.exp (a * t)) := by
    intro t
    rw [RCLike.im_to_complex, Complex.exp_im]
    simp only [ha, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.mul_im, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.neg_im]
    ring_nf
  constructor
  · have h2 : IntegrableOn (fun x : ℝ => RCLike.im (Complex.exp (a * x))) (Ioi 0) := hint.im
    exact h2.congr_fun (fun t _ => (hpt t).symm) measurableSet_Ioi
  · simp_rw [hpt]
    rw [integral_im hint, hval, RCLike.im_to_complex]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hden : (l : ℂ) ^ 2 + (ν : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < l ^ 2 + ν ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hdiv : -1 / a = ((l / (l ^ 2 + ν ^ 2) : ℝ) : ℂ) +
        ((ν / (l ^ 2 + ν ^ 2) : ℝ) : ℂ) * Complex.I := by
      have ha0 : a ≠ 0 := by
        intro h; rw [h] at hre; simp at hre
      rw [div_eq_iff ha0, ha]
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdiv]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re]
    ring

/-- the geometric series `1/(β sinh x) = Σ_k (2/β) e^{-(2k+1)x}` for `x > 0`. -/
lemma hasSum_inv_sinh (β x : ℝ) (hβ : 0 < β) (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 / β * Real.exp (-((2 * (k : ℝ) + 1) * x)))
      (1 / (β * Real.sinh x)) := by
  set u := Real.exp (-x) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := by rw [hu, Real.exp_lt_one_iff]; linarith
  have hg := hasSum_geometric_of_lt_one (r := u ^ 2) (by positivity)
    (by nlinarith)
  have hg2 := hg.mul_left (2 / β * u)
  have hterm : ∀ k : ℕ, 2 / β * u * (u ^ 2) ^ k = 2 / β * Real.exp (-((2 * (k : ℝ) + 1) * x)) := by
    intro k
    rw [hu, ← pow_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hsum : 2 / β * u * (1 - u ^ 2)⁻¹ = 1 / (β * Real.sinh x) := by
    have hex : Real.exp x = u⁻¹ := by rw [hu, Real.exp_neg, inv_inv]
    rw [Real.sinh_eq, hex, ← hu]
    have h1 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h2 : u⁻¹ - u ≠ 0 := by
      have : u < u⁻¹ := by
        rw [lt_inv_comm₀ hu0 hu0]
        calc u⁻¹ > 1 := by rw [gt_iff_lt, one_lt_inv₀ hu0]; exact hu1
          _ > u := hu1
      linarith
    field_simp
  rw [← hsum]
  exact hg2.congr_fun (fun k => (hterm k).symm)

/-- `sinh(x) ≥ (x/2) e^{x/2}` for `x ≥ 0`. -/
lemma sinh_ge (x : ℝ) (hx : 0 ≤ x) : x / 2 * Real.exp (x / 2) ≤ Real.sinh x := by
  have h2 := Real.sinh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  rw [h2]
  have hs : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have hc : Real.exp (x / 2) / 2 ≤ Real.cosh (x / 2) := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(x / 2))
    linarith
  have he := Real.exp_pos (x / 2)
  nlinarith

/-- the integrand of the coherent term is dominated by an exponential. -/
lemma kernel_bound (β ν t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
    ‖Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β)))‖ ≤
      |ν| / Real.pi * Real.exp (-(Real.pi / β) * t) := by
  set x := 2 * Real.pi * t / β with hxdef
  have hx : 0 < x := by positivity
  have hsh := sinh_ge x hx.le
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hsin : |Real.sin (ν * t)| ≤ |ν| * t := by
    have := Real.abs_sin_le_abs (x := ν * t)
    rwa [abs_mul, abs_of_pos ht] at this
  have hexp : Real.exp (-(Real.pi / β) * t) = (Real.exp (x / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [hxdef]; field_simp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (β * Real.sinh x)), hexp]
  have hpi := Real.pi_pos
  have hE := Real.exp_pos (x / 2)
  rw [mul_one_div, div_le_iff₀ (by positivity : 0 < β * Real.sinh x)]
  calc |Real.sin (ν * t)| ≤ |ν| * t := hsin
    _ = |ν| / Real.pi * (Real.exp (x / 2))⁻¹ * (β * (x / 2 * Real.exp (x / 2))) := by
        rw [hxdef]; field_simp
    _ ≤ |ν| / Real.pi * (Real.exp (x / 2))⁻¹ * (β * Real.sinh x) := by
        gcongr

/-- the coherent-term integrand is integrable on `(0, ∞)`. -/
lemma kernel_integrable (β ν : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))))
      (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => |ν| / Real.pi * Real.exp (-(Real.pi / β) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by have := Real.pi_pos; simp only [neg_lt_zero]; positivity) 0).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    exact kernel_bound β ν t hβ ht

/-- the `k`-th term of the series expansion of the coherent-term integrand. -/
noncomputable def Fk (β ν : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin (ν * t) * (2 / β * Real.exp (-((2 * (k : ℝ) + 1) * (2 * Real.pi * t / β))))

/-- `λ_k = (2k+1) 2π/β`. -/
noncomputable def lamk (β : ℝ) (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * (2 * Real.pi / β)

lemma lamk_pos (β : ℝ) (hβ : 0 < β) (k : ℕ) : 0 < lamk β k := by
  unfold lamk; have := Real.pi_pos; positivity

lemma Fk_eq (β ν : ℝ) (hβ : 0 < β) (k : ℕ) (t : ℝ) :
    Fk β ν k t = 2 / β * (Real.sin (ν * t) * Real.exp (-(lamk β k * t))) := by
  unfold Fk lamk
  have : (2 * (k : ℝ) + 1) * (2 * Real.pi * t / β) = (2 * (k : ℝ) + 1) * (2 * Real.pi / β) * t := by
    field_simp
  rw [this]; ring

lemma Fk_integrable (β ν : ℝ) (hβ : 0 < β) (k : ℕ) : IntegrableOn (Fk β ν k) (Ioi 0) := by
  have : IntegrableOn (fun t : ℝ => 2 / β * (Real.sin (ν * t) * Real.exp (-(lamk β k * t))))
      (Ioi 0) := ((sin_mul_exp_Ioi ν (lamk β k) (lamk_pos β hβ k)).1).const_mul (2 / β)
  refine this.congr_fun (fun t _ => (Fk_eq β ν hβ k t).symm) measurableSet_Ioi

lemma Fk_integral (β ν : ℝ) (hβ : 0 < β) (k : ℕ) :
    ∫ t in Ioi 0, Fk β ν k t = 2 / β * (ν / (ν ^ 2 + lamk β k ^ 2)) := by
  simp_rw [Fk_eq β ν hβ k]
  rw [integral_const_mul, (sin_mul_exp_Ioi ν (lamk β k) (lamk_pos β hβ k)).2]

lemma Fk_norm_integral_le (β ν : ℝ) (hβ : 0 < β) (k : ℕ) :
    ∫ t in Ioi 0, ‖Fk β ν k t‖ ≤ 8 * |ν| / (β * lamk β k ^ 2) := by
  set l := lamk β k with hl
  have hl0 : 0 < l := lamk_pos β hβ k
  have hgi : IntegrableOn (fun t : ℝ => 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hval : ∫ t in Ioi 0, 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t) =
      8 * |ν| / (β * l ^ 2) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
    ring
  rw [← hval]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hgi ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht' : 0 < t := ht
  show ‖Fk β ν k t‖ ≤ 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t)
  rw [Fk_eq β ν hβ k, ← hl, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : (0 : ℝ) < 2 / β)]
  have hsin : |Real.sin (ν * t)| ≤ |ν| * t := by
    have := Real.abs_sin_le_abs (x := ν * t)
    rwa [abs_mul, abs_of_pos ht'] at this
  have hte : t * Real.exp (-(l * t)) ≤ 2 / l * Real.exp (-(l / 2) * t) := by
    have hE := Real.exp_pos (l / 2 * t)
    have hA : t * Real.exp (-(l / 2) * t) ≤ 2 / l := by
      have h1 : l / 2 * t ≤ Real.exp (l / 2 * t) := by
        have := Real.add_one_le_exp (l / 2 * t); linarith
      have e : Real.exp (-(l / 2) * t) = (Real.exp (l / 2 * t))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [e, ← div_eq_mul_inv, div_le_iff₀ hE]
      calc t = 2 / l * (l / 2 * t) := by field_simp
        _ ≤ 2 / l * Real.exp (l / 2 * t) := by gcongr
    have e2 : Real.exp (-(l * t)) = Real.exp (-(l / 2) * t) * Real.exp (-(l / 2) * t) := by
      rw [← Real.exp_add]; ring_nf
    have hE3 := Real.exp_pos (-(l / 2) * t)
    calc t * Real.exp (-(l * t)) = (t * Real.exp (-(l / 2) * t)) * Real.exp (-(l / 2) * t) := by
          rw [e2]; ring
      _ ≤ 2 / l * Real.exp (-(l / 2) * t) := by gcongr
  have hE := Real.exp_pos (-(l * t))
  calc 2 / β * (|Real.sin (ν * t)| * Real.exp (-(l * t)))
      ≤ 2 / β * (|ν| * t * Real.exp (-(l * t))) := by gcongr
    _ = 2 / β * |ν| * (t * Real.exp (-(l * t))) := by ring
    _ ≤ 2 / β * |ν| * (2 / l * Real.exp (-(l / 2) * t)) := by gcongr
    _ = 2 / β * |ν| * (2 / l) * Real.exp (-(l / 2) * t) := by ring

lemma Fk_summable (β ν : ℝ) (hβ : 0 < β) :
    Summable (fun k : ℕ => ∫ t in Ioi 0, ‖Fk β ν k t‖) := by
  have hpi := Real.pi_pos
  set C := 8 * |ν| / (β * (2 * Real.pi / β) ^ 2) with hC
  have hsum : Summable (fun k : ℕ => C * (1 / ((k : ℝ) + 1) ^ 2)) := by
    refine Summable.mul_left C ?_
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    have h2 := (summable_nat_add_iff 1).mpr this
    refine h2.congr (fun k => ?_)
    push_cast; ring
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
    (fun k => ?_) hsum
  refine (Fk_norm_integral_le β ν hβ k).trans ?_
  rw [hC]
  unfold lamk
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb : 0 < 2 * Real.pi / β := by positivity
  rw [mul_pow, div_mul_div_comm, mul_one]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h1 : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
  calc β * (2 * Real.pi / β) ^ 2 * ((k : ℝ) + 1) ^ 2
      ≤ β * (2 * Real.pi / β) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by gcongr
    _ = β * ((2 * (k : ℝ) + 1) ^ 2 * (2 * Real.pi / β) ^ 2) := by ring

/-- **The principal-value kernel integral**:
`∫_0^∞ sin(νt)/(β sinh(2πt/β)) dt = tanh(βν/4)/4`. -/
theorem sinh_integral (β ν : ℝ) (hβ : 0 < β) :
    ∫ t in Ioi 0, Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))) =
      Real.tanh (β * ν / 4) / 4 := by
  have hpi := Real.pi_pos
  have hpt : EqOn (fun t : ℝ => Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))))
      (fun t => ∑' k : ℕ, Fk β ν k t) (Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    have hx : 0 < 2 * Real.pi * t / β := by positivity
    exact (((hasSum_inv_sinh β _ hβ hx).mul_left (Real.sin (ν * t))).tsum_eq).symm
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [← integral_tsum_of_summable_integral_norm (fun k => Fk_integrable β ν hβ k)
    (Fk_summable β ν hβ)]
  simp_rw [Fk_integral β ν hβ]
  have hT := (hasSum_tanh (β * ν / (2 * Real.pi))).mul_left (1 / (4 * Real.pi))
  have hH : HasSum (fun k : ℕ => 2 / β * (ν / (ν ^ 2 + lamk β k ^ 2)))
      (Real.tanh (β * ν / 4) / 4) := by
    have e1 : Real.pi * (β * ν / (2 * Real.pi)) / 2 = β * ν / 4 := by field_simp; ring
    rw [e1] at hT
    have e2 : 1 / (4 * Real.pi) * (Real.pi * Real.tanh (β * ν / 4)) = Real.tanh (β * ν / 4) / 4 := by
      field_simp
    rw [e2] at hT
    refine hT.congr_fun (fun k => ?_)
    unfold lamk
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : ν ^ 2 + ((2 * (k : ℝ) + 1) * (2 * Real.pi / β)) ^ 2 ≠ 0 := by positivity
    have h2 : (β * ν / (2 * Real.pi)) ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  exact hH.tsum_eq

/-- complex form used for the coherent term:
`∫_0^∞ c(t) (e^{itν} - e^{-itν}) dt = (i/2) tanh(βν/4)`, `c(t) = 1/(β sinh(2πt/β))`. -/
theorem coh_kernel_integral (β ν : ℝ) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => ((1 / (β * Real.sinh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Ioi 0) ∧
    ∫ t in Ioi 0, ((1 / (β * Real.sinh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
      Complex.I / 2 * (Real.tanh (β * ν / 4) : ℂ) := by
  have hpt : ∀ t : ℝ, ((1 / (β * Real.sinh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
      (2 * Complex.I) * ((Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))) : ℝ) : ℂ) := by
    intro t
    have e : Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)) =
        2 * Complex.I * Complex.sin ((ν * t : ℝ) : ℂ) := by
      rw [Complex.sin]
      push_cast
      have h1 : Complex.I * (t : ℂ) * ν = (ν : ℂ) * t * Complex.I := by ring
      rw [h1, neg_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e, ← Complex.ofReal_sin]
    push_cast
    ring
  have hint := kernel_integrable β ν hβ
  constructor
  · have : IntegrableOn (fun t : ℝ => (2 * Complex.I) *
        ((Real.sin (ν * t) * (1 / (β * Real.sinh (2 * Real.pi * t / β))) : ℝ) : ℂ)) (Ioi 0) :=
      (hint.ofReal).const_mul _
    exact this.congr_fun (fun t _ => (hpt t).symm) measurableSet_Ioi
  · simp_rw [hpt]
    rw [integral_const_mul, integral_complex_ofReal, sinh_integral β ν hβ]
    push_cast
    ring

end W54

end SinhPart

section SpecPart

open Matrix MeasureTheory

namespace W54
open StationarityTest

variable {n q : ℕ}

/-- entrywise integrability of an operator-valued function -/
def EntInt (F : ℝ → Op n q) : Prop := ∀ a b, Integrable (fun t => F t a b)

/-- entrywise integrability on a set -/
def EntIntOn (S : Set ℝ) (F : ℝ → Op n q) : Prop := ∀ a b, IntegrableOn (fun t => F t a b) S

lemma matInt_conj (P Q : Op n q) (F : ℝ → Op n q) (hF : EntInt F) :
    matInt (fun t => P * F t * Q) = P * matInt F * Q := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_mul_const, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_const_mul]
    · intro a _; exact (hF a b).const_mul _
  · intro b _
    exact (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _

lemma matIntOn_conj (S : Set ℝ) (P Q : Op n q) (F : ℝ → Op n q) (hF : EntIntOn S F) :
    matIntOn S (fun t => P * F t * Q) = P * matIntOn S F * Q := by
  ext y z
  simp only [matIntOn, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_mul_const, integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_const_mul]
    · intro a _; exact (hF a b).const_mul _
  · intro b _
    exact (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _

lemma entInt_conj (P Q : Op n q) (F : ℝ → Op n q) (hF : EntInt F) :
    EntInt (fun t => P * F t * Q) := by
  intro y z
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ (fun b _ =>
    (integrable_finsetSum _ (fun a _ => (hF a b).const_mul _)).mul_const _)

lemma matInt_smul (c : ℂ) (F : ℝ → Op n q) : matInt (fun t => c • F t) = c • matInt F := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul]

lemma matInt_add (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    matInt (fun t => F t + G t) = matInt F + matInt G := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.add_apply]
  rw [integral_add (hF y z) (hG y z)]

lemma matInt_sub (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    matInt (fun t => F t - G t) = matInt F - matInt G := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.sub_apply]
  rw [integral_sub (hF y z) (hG y z)]

lemma matInt_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → Op n q) (hF : ∀ i ∈ s, EntInt (F i)) :
    matInt (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, matInt (F i) := by
  ext y z
  simp only [matInt, Matrix.of_apply, Matrix.sum_apply]
  rw [integral_finsetSum]
  intro i hi; exact hF i hi y z

/-- the matrix exponential of a conjugated diagonal matrix -/
lemma exp_conj_diag (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (c : ℂ) :
    NormedSpace.exp (c • (U * diagonal (fun j => (E j : ℂ)) * star U)) =
      U * diagonal (fun j => Complex.exp (c * E j)) * star U := by
  have hunit : IsUnit U := ⟨⟨U, star U, hU', hU⟩, rfl⟩
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hU
  have h1 : c • (U * diagonal (fun j => (E j : ℂ)) * star U) =
      U * diagonal (fun j => c * (E j : ℂ)) * U⁻¹ := by
    rw [hinv]
    have : diagonal (fun j => c * (E j : ℂ)) = c • diagonal (fun j => (E j : ℂ)) := by
      ext a b; by_cases h : a = b <;> simp [h]
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hinv, Pi.exp_def]
  simp_rw [← Complex.exp_eq_exp_ℂ]

/-- the Heisenberg evolution in the eigenbasis -/
lemma heis_eq (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) (Y : Op n q) :
    heis (U * diagonal (fun j => (E j : ℂ)) * star U) t Y =
      U * (diagonal (fun j => Complex.exp (Complex.I * t * E j)) * (star U * Y * U) *
        diagonal (fun j => Complex.exp (-(Complex.I * t) * E j))) * star U := by
  unfold heis
  rw [exp_conj_diag U hU hU' E, exp_conj_diag U hU hU' E]
  simp only [Matrix.mul_assoc]

lemma diag_sandwich_apply (a b : QAlgorithms.Qubits (n * q) → ℂ) (Y : Op n q) (j k) :
    (diagonal a * Y * diagonal b) j k = a j * Y j k * b k := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- the normalization of the Fourier transform of the Gaussian filter -/
noncomputable def gK (σ : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi) * Real.sqrt (σ * Real.sqrt (2 / Real.pi)) * Real.sqrt (Real.pi / σ ^ 2)

/-- the Fourier transform `ĝ(x) = K e^{-x²/(4σ²)}` of the Gaussian filter -/
noncomputable def gh (σ x : ℝ) : ℝ := gK σ * Real.exp (-(x ^ 2 / (4 * σ ^ 2)))

lemma oft_scalar (σ x : ℝ) (hσ : 0 < σ) :
    Integrable (fun t : ℝ => Complex.exp (-(Complex.I * x * t)) * (filterF σ t : ℂ)) ∧
    ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (-(Complex.I * x * t)) * (filterF σ t : ℂ) = (gh σ x : ℂ) := by
  have hb : (-(σ : ℂ) ^ 2).re < 0 := by
    have : (-(σ : ℂ) ^ 2) = ((-σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]; nlinarith
  have hpt : ∀ t : ℝ, Complex.exp (-(Complex.I * x * t)) * (filterF σ t : ℂ) =
      (Real.sqrt (σ * Real.sqrt (2 / Real.pi)) : ℂ) *
        Complex.exp (-(σ : ℂ) ^ 2 * t ^ 2 + (-(Complex.I * x)) * t + 0) := by
    intro t
    unfold filterF
    push_cast
    rw [show -(σ : ℂ) ^ 2 * (t : ℂ) ^ 2 + (-(Complex.I * x)) * t + 0 =
      (-((σ : ℂ) ^ 2 * (t : ℂ) ^ 2)) + (-(Complex.I * x * t)) by ring, Complex.exp_add]
    ring
  constructor
  · have := (integrable_cexp_quadratic' hb (-(Complex.I * x)) 0).const_mul
      (Real.sqrt (σ * Real.sqrt (2 / Real.pi)) : ℂ)
    exact this.congr (Filter.Eventually.of_forall fun t => (hpt t).symm)
  · simp_rw [hpt]
    rw [integral_const_mul, integral_cexp_quadratic hb]
    unfold gh gK
    have hpi := Real.pi_pos
    have e1 : ((Real.pi : ℂ) / -(-(σ : ℂ) ^ 2)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / σ ^ 2) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      ring_nf
    rw [e1]
    have e2 : (0 : ℂ) - (-(Complex.I * x)) ^ 2 / (4 * -(σ : ℂ) ^ 2) =
        ((-(x ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) := by
      have hσ2 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e2, ← Complex.ofReal_exp]
    push_cast
    ring

/-- the operator Fourier transform in the eigenbasis: entries `A'_{jk} ĝ(ω - ν_{jk})` -/
noncomputable def Dm (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (σ ω : ℝ) : Op n q :=
  Matrix.of fun j k => (star U * A * U) j k * (gh σ (ω - (E j - E k)) : ℂ)

lemma smul_conj (c : ℂ) (U Y V : Op n q) : c • (U * Y * V) = U * (c • Y) * V := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma oft_integrand_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (σ ω t : ℝ) (j k) :
    ((Complex.exp (-(Complex.I * ω * t)) * (filterF σ t : ℂ)) •
      (diagonal (fun j => Complex.exp (Complex.I * t * E j)) * (star U * A * U) *
        diagonal (fun j => Complex.exp (-(Complex.I * t) * E j)))) j k =
    (star U * A * U) j k *
      (Complex.exp (-(Complex.I * ((ω - (E j - E k) : ℝ) : ℂ) * t)) * (filterF σ t : ℂ)) := by
  rw [Matrix.smul_apply, diag_sandwich_apply, smul_eq_mul]
  have : Complex.exp (-(Complex.I * ((ω - (E j - E k) : ℝ) : ℂ) * t)) =
      Complex.exp (-(Complex.I * ω * t)) * Complex.exp (Complex.I * t * E j) *
        Complex.exp (-(Complex.I * t) * E k) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this]
  ring

lemma oft_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω : ℝ) :
    oft (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω = U * Dm U A E σ ω * star U := by
  unfold oft
  have hfun : (fun t : ℝ => (Complex.exp (-(Complex.I * ω * t)) * (filterF σ t : ℂ)) •
      heis (U * diagonal (fun j => (E j : ℂ)) * star U) t A) = fun t : ℝ =>
      U * ((Complex.exp (-(Complex.I * ω * t)) * (filterF σ t : ℂ)) •
        (diagonal (fun j => Complex.exp (Complex.I * t * E j)) * (star U * A * U) *
          diagonal (fun j => Complex.exp (-(Complex.I * t) * E j)))) * star U := by
    funext t
    rw [heis_eq U hU hU' E]
    exact smul_conj _ U _ (star U)
  rw [hfun, matInt_conj]
  · rw [smul_conj]
    congr 1
    congr 1
    ext j k
    rw [Matrix.smul_apply, smul_eq_mul]
    simp only [matInt, Matrix.of_apply, Dm]
    simp_rw [oft_integrand_apply]
    rw [integral_const_mul, mul_left_comm, (oft_scalar σ _ hσ).2]
  · intro j k
    simp_rw [oft_integrand_apply]
    exact (oft_scalar σ _ hσ).1.const_mul _

/-- `I₁(ν₁, ν₂) = ∫ γ(ω) ĝ(ω-ν₁) ĝ(ω-ν₂) dω` -/
noncomputable def I1 (β σ ν1 ν2 : ℝ) : ℝ :=
  ∫ ω, gammaM β σ ω * gh σ (ω - ν1) * gh σ (ω - ν2)

lemma gammaM_le_one (β σ ω : ℝ) (hβ : 0 ≤ β) : |gammaM β σ ω| ≤ 1 := by
  unfold gammaM
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ max (ω + β * σ ^ 2 / 2) 0 := le_max_right _ _
  nlinarith

lemma gammaM_cont (β σ : ℝ) : Continuous (gammaM β σ) := by
  unfold gammaM; fun_prop

lemma gh_cont (σ : ℝ) : Continuous (gh σ) := by
  unfold gh; fun_prop

lemma gh_abs_le (σ x : ℝ) : |gh σ x| ≤ |gK σ| := by
  unfold gh
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-(x ^ 2 / (4 * σ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ x ^ 2 / (4 * σ ^ 2) := by positivity
    linarith
  have h0 := abs_nonneg (gK σ)
  nlinarith

lemma gh_integrable (σ ν : ℝ) (hσ : 0 < σ) : Integrable (fun ω => gh σ (ω - ν)) := by
  unfold gh
  have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := (h1.comp_sub_right ν).const_mul (gK σ)
  refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Function.comp]
  congr 2
  ring

lemma I1_integrable (β σ ν1 ν2 : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ) :
    Integrable (fun ω => gammaM β σ ω * gh σ (ω - ν1) * gh σ (ω - ν2)) := by
  have h := (gh_integrable σ ν1 hσ).bdd_mul (f := fun ω => gammaM β σ ω * gh σ (ω - ν2))
    (c := |gK σ|)
    (((gammaM_cont β σ).mul ((gh_cont σ).comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      have := gammaM_le_one β σ ω hβ
      have := gh_abs_le σ (ω - ν2)
      have := abs_nonneg (gammaM β σ ω)
      have := abs_nonneg (gh σ (ω - ν2))
      nlinarith)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  ring

lemma max_neg_eq (u : ℝ) : max (-u) 0 = max u 0 - u := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

/-- detailed balance of the transition weights -/
lemma I1_detailed_balance (β σ ν1 ν2 : ℝ) (hσ : 0 < σ) :
    Real.exp (β * (ν1 + ν2) / 2) * I1 β σ ν1 ν2 = I1 β σ (-ν1) (-ν2) := by
  have hσ2 : σ ≠ 0 := hσ.ne'
  set F : ℝ → ℝ := fun ω => gammaM β σ ω * gh σ (ω + ν1) * gh σ (ω + ν2) with hF
  have h1 : I1 β σ (-ν1) (-ν2) = ∫ ω, F ω := by
    unfold I1; simp only [hF, sub_neg_eq_add]
  have h2 : ∫ ω, F ω = ∫ ω, F (-(β * σ ^ 2) - ω) := (integral_sub_left_eq_self F volume _).symm
  have key : ∀ ω, F (-(β * σ ^ 2) - ω) =
      Real.exp (β * (ν1 + ν2) / 2) * (gammaM β σ ω * gh σ (ω - ν1) * gh σ (ω - ν2)) := by
    intro ω
    simp only [hF, gammaM, gh]
    have hmax : max (-(β * σ ^ 2) - ω + β * σ ^ 2 / 2) 0 =
        max (ω + β * σ ^ 2 / 2) 0 - (ω + β * σ ^ 2 / 2) := by
      rw [← max_neg_eq]; congr 1; ring
    rw [hmax]
    set M := max (ω + β * σ ^ 2 / 2) 0
    calc Real.exp (-(β * (M - (ω + β * σ ^ 2 / 2)))) *
          (gK σ * Real.exp (-((-(β * σ ^ 2) - ω + ν1) ^ 2 / (4 * σ ^ 2)))) *
          (gK σ * Real.exp (-((-(β * σ ^ 2) - ω + ν2) ^ 2 / (4 * σ ^ 2))))
        = gK σ * gK σ * (Real.exp (-(β * (M - (ω + β * σ ^ 2 / 2)))) *
          Real.exp (-((-(β * σ ^ 2) - ω + ν1) ^ 2 / (4 * σ ^ 2))) *
          Real.exp (-((-(β * σ ^ 2) - ω + ν2) ^ 2 / (4 * σ ^ 2)))) := by ring
      _ = gK σ * gK σ * Real.exp (-(β * (M - (ω + β * σ ^ 2 / 2))) +
          -((-(β * σ ^ 2) - ω + ν1) ^ 2 / (4 * σ ^ 2)) +
          -((-(β * σ ^ 2) - ω + ν2) ^ 2 / (4 * σ ^ 2))) := by
          rw [Real.exp_add, Real.exp_add]
      _ = gK σ * gK σ * Real.exp (β * (ν1 + ν2) / 2 + -(β * M) +
          -((ω - ν1) ^ 2 / (4 * σ ^ 2)) + -((ω - ν2) ^ 2 / (4 * σ ^ 2))) := by
          congr 2
          field_simp
          ring
      _ = Real.exp (β * (ν1 + ν2) / 2) * (Real.exp (-(β * M)) *
          (gK σ * Real.exp (-((ω - ν1) ^ 2 / (4 * σ ^ 2)))) *
          (gK σ * Real.exp (-((ω - ν2) ^ 2 / (4 * σ ^ 2))))) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h1, h2]
  simp_rw [key]
  rw [integral_const_mul]
  rfl

/-- `e^{itE}` and `e^{-itE}` as diagonal matrices -/
noncomputable def dgp (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : Op n q :=
  diagonal (fun j => Complex.exp (Complex.I * t * E j))

noncomputable def dgm (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : Op n q :=
  diagonal (fun j => Complex.exp (-(Complex.I * t) * E j))

lemma dgm_mul_dgp (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : dgm E t * dgp E t = 1 := by
  unfold dgm dgp
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext j
  rw [← Complex.exp_add]; ring_nf; simp

lemma dgp_ct (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : (dgp E t)ᴴ = dgm E t := by
  unfold dgm dgp
  rw [diagonal_conjTranspose]
  congr 1; funext j
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma dgm_ct (E : QAlgorithms.Qubits (n * q) → ℝ) (t : ℝ) : (dgm E t)ᴴ = dgp E t := by
  rw [← dgp_ct, conjTranspose_conjTranspose]

lemma unit_cancel (U : Op n q) (hU : star U * U = 1) (W : Op n q) : star U * (U * W) = W := by
  rw [← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma conj_ct (U Y : Op n q) : (U * Y * star U)ᴴ = U * Yᴴ * star U := by
  rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma oftT_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω t : ℝ) :
    oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t =
      U * (dgp E t * Dm U A E σ ω * dgm E t) * star U := by
  unfold oftT
  rw [oft_eig U hU hU' E A σ hσ, heis_eq U hU hU' E]
  unfold dgp dgm
  congr 3
  simp only [Matrix.mul_assoc, unit_cancel U hU, hU, Matrix.mul_one]

lemma oftT_sq (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (σ : ℝ) (hσ : 0 < σ) (ω t : ℝ) :
    (oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t)ᴴ *
      oftT (U * diagonal (fun j => (E j : ℂ)) * star U) σ A ω t =
      U * dgp E t * ((Dm U A E σ ω)ᴴ * Dm U A E σ ω) * (dgm E t * star U) := by
  rw [oftT_eig U hU hU' E A σ hσ, conj_ct, conjTranspose_mul, conjTranspose_mul, dgp_ct, dgm_ct]
  simp only [Matrix.mul_assoc, unit_cancel U hU]
  congr 2
  rw [← Matrix.mul_assoc (dgm E t) (dgp E t), dgm_mul_dgp, Matrix.one_mul]

/-- `M = ∫ γ(ω) D(ω)† D(ω) dω` in the eigenbasis -/
noncomputable def Mm (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) : Op n q :=
  matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))

lemma DmDm_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ ω : ℝ) (j k) :
    (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) j k =
      ∑ l, star ((star U * A * U) l j) * (star U * A * U) l k *
        ((gammaM β σ ω * gh σ (ω - (E l - E j)) * gh σ (ω - (E l - E k)) : ℝ) : ℂ) := by
  unfold Dm
  generalize star U * A * U = B
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma entInt_DmDm (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) : EntInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) := by
  intro j k
  simp_rw [DmDm_apply]
  exact integrable_finsetSum _ (fun l _ =>
    ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _)

lemma Mm_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (j k) :
    Mm U A E β σ j k = ∑ l, star ((star U * A * U) l j) * (star U * A * U) l k *
        (I1 β σ (E l - E j) (E l - E k) : ℂ) := by
  simp only [Mm, matInt, Matrix.of_apply]
  simp_rw [DmDm_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [integral_const_mul, integral_complex_ofReal]
    rfl
  · intro l _; exact ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _

lemma cohQ_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ) (t : ℝ) :
    cohQ (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A t =
      U * dgp E t * Mm U A E β σ * (dgm E t * star U) := by
  unfold cohQ
  simp_rw [oftT_sq U hU hU' E A σ hσ, smul_conj]
  rw [matInt_conj _ _ _ (entInt_DmDm U A E β σ hβ hσ)]
  rfl

lemma coh_entry (E : QAlgorithms.Qubits (n * q) → ℝ) (M : Op n q) (c t : ℝ) (j k) :
    (((c : ℝ) : ℂ) • (dgp E t * M * dgm E t - dgp E (-t) * M * dgm E (-t))) j k =
      M j k * (((c : ℝ) : ℂ) * (Complex.exp (Complex.I * t * ((E j - E k : ℝ) : ℂ)) -
        Complex.exp (-(Complex.I * t * ((E j - E k : ℝ) : ℂ))))) := by
  rw [Matrix.smul_apply, Matrix.sub_apply, dgp, dgm, dgp, dgm, diag_sandwich_apply,
    diag_sandwich_apply, smul_eq_mul]
  have e1 : Complex.exp (Complex.I * t * E j) * Complex.exp (-(Complex.I * t) * E k) =
      Complex.exp (Complex.I * t * ((E j - E k : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * E j) *
      Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * E k) =
      Complex.exp (-(Complex.I * t * ((E j - E k : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc ((c : ℝ) : ℂ) * (Complex.exp (Complex.I * t * E j) * M j k *
        Complex.exp (-(Complex.I * t) * E k) -
        Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * E j) * M j k *
        Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * E k))
      = M j k * (((c : ℝ) : ℂ) * (Complex.exp (Complex.I * t * E j) *
          Complex.exp (-(Complex.I * t) * E k) -
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * E j) *
          Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * E k))) := by ring
    _ = _ := by rw [e1, e2]

lemma coherent_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (J : ℝ → ℂ)
    (hJ : ∀ ν : ℝ, IntegrableOn (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) = J ν) :
    coherent (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A =
      U * Matrix.of (fun j k => Mm U A E β σ j k * J (E j - E k)) * star U := by
  unfold coherent
  have hfun : (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) •
      (cohQ (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A t -
        cohQ (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A (-t))) =
      fun t : ℝ => U * (((cKernel β t : ℝ) : ℂ) • (dgp E t * Mm U A E β σ * dgm E t -
        dgp E (-t) * Mm U A E β σ * dgm E (-t))) * star U := by
    funext t
    rw [cohQ_eig U hU hU' E A β σ hβ hσ, cohQ_eig U hU hU' E A β σ hβ hσ, ← smul_conj]
    congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
  rw [hfun, matIntOn_conj]
  · congr 2
    ext j k
    simp only [matIntOn, Matrix.of_apply]
    simp_rw [coh_entry]
    rw [integral_const_mul, (hJ _).2]
  · intro j k
    simp_rw [coh_entry]
    exact (hJ _).1.const_mul _

lemma entInt_add (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    EntInt (fun t => F t + G t) := fun a b => by
  simp only [Matrix.add_apply]; exact (hF a b).add (hG a b)

lemma entInt_sub (F G : ℝ → Op n q) (hF : EntInt F) (hG : EntInt G) :
    EntInt (fun t => F t - G t) := fun a b => by
  simp only [Matrix.sub_apply]; exact (hF a b).sub (hG a b)

lemma entInt_smul (c : ℂ) (F : ℝ → Op n q) (hF : EntInt F) : EntInt (fun t => c • F t) :=
  fun a b => by simp only [Matrix.smul_apply, smul_eq_mul]; exact (hF a b).const_mul c

lemma entInt_mul_const (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    EntInt (fun t => F t * Y) := by
  have := entInt_conj 1 Y F hF
  simpa only [Matrix.one_mul] using this

lemma entInt_const_mul (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    EntInt (fun t => Y * F t) := by
  have := entInt_conj Y 1 F hF
  simpa only [Matrix.mul_one] using this

lemma matInt_mul_const (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    matInt (fun t => F t * Y) = matInt F * Y := by
  have := matInt_conj 1 Y F hF
  simpa only [Matrix.one_mul] using this

lemma matInt_const_mul (F : ℝ → Op n q) (Y : Op n q) (hF : EntInt F) :
    matInt (fun t => Y * F t) = Y * matInt F := by
  have := matInt_conj Y 1 F hF
  simpa only [Matrix.mul_one] using this

lemma DYD_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ ω : ℝ) (Y : Op n q) (j k) :
    (((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) j k =
      ∑ b, ∑ a, (star U * A * U) j a * Y a b * star ((star U * A * U) k b) *
        ((gammaM β σ ω * gh σ (ω - (E j - E a)) * gh σ (ω - (E k - E b)) : ℝ) : ℂ) := by
  unfold Dm
  generalize star U * A * U = B
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

lemma entInt_DYD (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) :
    EntInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) := by
  intro j k
  simp_rw [DYD_apply]
  exact integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun a _ =>
    ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _))

/-- the transition part `T(Y) = ∫ γ(ω) D(ω) Y D(ω)† dω` in the eigenbasis -/
lemma Tm_apply (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) (j k) :
    matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) j k =
      ∑ b, ∑ a, (star U * A * U) j a * Y a b * star ((star U * A * U) k b) *
        (I1 β σ (E j - E a) (E k - E b) : ℂ) := by
  simp only [matInt, Matrix.of_apply]
  simp_rw [DYD_apply]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    · intro a _; exact ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _
  · intro b _
    exact integrable_finsetSum _ (fun a _ => ((I1_integrable β σ _ _ hβ hσ).ofReal).const_mul _)

/-- the dissipative integrand commutes with the change of basis -/
lemma dis_conj (U : Op n q) (hU : star U * U = 1) (D Y : Op n q) (g : ℂ) :
    g • ((U * D * star U) * (U * Y * star U) * (U * D * star U)ᴴ -
      (1 / 2 : ℂ) • ((U * D * star U)ᴴ * (U * D * star U) * (U * Y * star U) +
        (U * Y * star U) * ((U * D * star U)ᴴ * (U * D * star U)))) =
    U * (g • (D * Y * Dᴴ - (1 / 2 : ℂ) • (Dᴴ * D * Y + Y * (Dᴴ * D)))) * star U := by
  rw [conj_ct]
  simp only [Matrix.mul_assoc, unit_cancel U hU, smul_sub, smul_add, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma X_conj (U : Op n q) (hU' : U * star U = 1) (X : Op n q) :
    X = U * (star U * X * U) * star U := by
  simp only [← Matrix.mul_assoc, hU', Matrix.one_mul]
  simp only [Matrix.mul_assoc, hU', Matrix.mul_one]

/-- the dissipative integrand of Definition 2.17 -/
noncomputable def disF (G : Op n q) (β σ : ℝ) (A X : Op n q) (ω : ℝ) : Op n q :=
  ((gammaM β σ ω : ℝ) : ℂ) •
    (oft G σ A ω * X * (oft G σ A ω)ᴴ -
      (1 / 2 : ℂ) • ((oft G σ A ω)ᴴ * oft G σ A ω * X + X * ((oft G σ A ω)ᴴ * oft G σ A ω)))

lemma lindbladSigma_eq (G : Op n q) (β σ : ℝ) (A X : Op n q) :
    lindbladSigma G β σ A X = (-Complex.I) • (coherent G β σ A * X - X * coherent G β σ A) +
      matInt (disF G β σ A X) := rfl

/-- the inner (eigenbasis) dissipative integrand -/
noncomputable def innerF (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ)
    (Y : Op n q) (ω : ℝ) : Op n q :=
  ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ -
    (1 / 2 : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω * Y + Y * ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)))

lemma disF_eig (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hσ : 0 < σ) (X : Op n q)
    (ω : ℝ) :
    disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A X ω =
      U * innerF U A E β σ (star U * X * U) ω * star U := by
  unfold disF innerF
  rw [oft_eig U hU hU' E A σ hσ]
  conv_lhs => rw [X_conj U hU' X]
  exact dis_conj U hU _ _ _

lemma innerF_split (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ)
    (Y : Op n q) (ω : ℝ) :
    innerF U A E β σ Y ω =
      ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ) -
        (1 / 2 : ℂ) • ((((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) * Y +
          Y * (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))) := by
  unfold innerF
  rw [smul_sub, smul_comm _ (1 / 2 : ℂ), smul_add, Matrix.smul_mul, Matrix.mul_smul]

lemma entInt_innerF (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) : EntInt (innerF U A E β σ Y) := by
  have h := entInt_sub _ _ (entInt_DYD U A E β σ hβ hσ Y)
    (entInt_smul (1 / 2 : ℂ) _ (entInt_add _ _
      (entInt_mul_const _ Y (entInt_DmDm U A E β σ hβ hσ))
      (entInt_const_mul _ Y (entInt_DmDm U A E β σ hβ hσ))))
  have hfun : innerF U A E β σ Y = fun ω =>
      ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ) -
        (1 / 2 : ℂ) • ((((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) * Y +
          Y * (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))) := by
    funext ω; exact innerF_split U A E β σ Y ω
  rw [hfun]; exact h

lemma matInt_innerF (U A : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ) (β σ : ℝ) (hβ : 0 ≤ β)
    (hσ : 0 < σ) (Y : Op n q) :
    matInt (innerF U A E β σ Y) =
      matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ)) -
        (1 / 2 : ℂ) • (Mm U A E β σ * Y + Y * Mm U A E β σ) := by
  have hfun : innerF U A E β σ Y = fun ω =>
      ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Y * (Dm U A E σ ω)ᴴ) -
        (1 / 2 : ℂ) • ((((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω)) * Y +
          Y * (((gammaM β σ ω : ℝ) : ℂ) • ((Dm U A E σ ω)ᴴ * Dm U A E σ ω))) := by
    funext ω; exact innerF_split U A E β σ Y ω
  rw [hfun, matInt_sub _ _ (entInt_DYD U A E β σ hβ hσ Y)
    (entInt_smul (1 / 2 : ℂ) _ (entInt_add _ _
      (entInt_mul_const _ Y (entInt_DmDm U A E β σ hβ hσ))
      (entInt_const_mul _ Y (entInt_DmDm U A E β σ hβ hσ))))]
  rw [matInt_smul, matInt_add _ _ (entInt_mul_const _ Y (entInt_DmDm U A E β σ hβ hσ))
      (entInt_const_mul _ Y (entInt_DmDm U A E β σ hβ hσ)),
    matInt_mul_const _ _ (entInt_DmDm U A E β σ hβ hσ),
    matInt_const_mul _ _ (entInt_DmDm U A E β σ hβ hσ)]
  rfl

lemma entInt_disF (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (β σ : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (X : Op n q) : EntInt (disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A X) := by
  have := entInt_conj U (star U) _ (entInt_innerF U A E β σ hβ hσ (star U * X * U))
  intro a b
  refine (this a b).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [disF_eig U hU hU' E A β σ hσ]

/-- additivity of the dissipative integrand in `X` -/
lemma disF_add (G : Op n q) (β σ : ℝ) (A X X' : Op n q) (ω : ℝ) :
    disF G β σ A (X + X') ω = disF G β σ A X ω + disF G β σ A X' ω := by
  unfold disF
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

lemma disF_smul (G : Op n q) (β σ : ℝ) (A X : Op n q) (c : ℂ) (ω : ℝ) :
    disF G β σ A (c • X) ω = c • disF G β σ A X ω := by
  unfold disF
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

lemma lindbladSigma_add (G : Op n q) (β σ : ℝ) (A X X' : Op n q)
    (hint : ∀ X, EntInt (disF G β σ A X)) :
    lindbladSigma G β σ A (X + X') = lindbladSigma G β σ A X + lindbladSigma G β σ A X' := by
  simp only [lindbladSigma_eq]
  have : disF G β σ A (X + X') = fun ω => disF G β σ A X ω + disF G β σ A X' ω := by
    funext ω; exact disF_add G β σ A X X' ω
  rw [this, matInt_add _ _ (hint X) (hint X')]
  simp only [Matrix.mul_add, Matrix.add_mul]
  module

lemma lindbladSigma_smul (G : Op n q) (β σ : ℝ) (A X : Op n q) (c : ℂ) :
    lindbladSigma G β σ A (c • X) = c • lindbladSigma G β σ A X := by
  simp only [lindbladSigma_eq]
  have : disF G β σ A (c • X) = fun ω => c • disF G β σ A X ω := by
    funext ω; exact disF_smul G β σ A X c ω
  rw [this, matInt_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  module

/-- `tr[ρ N†[O]] = tr[O N[ρ]]` for a linear superoperator `N` -/
lemma trace_adjointSO (N : Op n q →ₗ[ℂ] Op n q) (ρ O : Op n q) :
    trace (ρ * adjointSO N O) = trace (O * N ρ) := by
  have hρ := matrix_eq_sum_single ρ
  conv_rhs => rw [hρ]
  simp only [map_sum, Matrix.mul_sum, trace_sum]
  simp only [trace, Matrix.diag, Matrix.mul_apply, adjointSO, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  have : single y z (ρ y z) = ρ y z • single y z (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- the scalar identity behind detailed balance:
`½ tanh(β(E_j-E_k)/4)(p_k - p_j) - ½(p_k + p_j) = -Z⁻¹ e^{-β(E_j+E_k)/2}`. -/
lemma tanh_scalar (β Z ej ek : ℝ) :
    1 / 2 * Real.tanh (β * (ej - ek) / 4) *
        (Z⁻¹ * Real.exp (-(β * ek)) - Z⁻¹ * Real.exp (-(β * ej))) -
      1 / 2 * (Z⁻¹ * Real.exp (-(β * ek)) + Z⁻¹ * Real.exp (-(β * ej))) =
      -(Z⁻¹ * Real.exp (-(β * (ej + ek)) / 2)) := by
  set x := β * (ej - ek) / 4 with hx
  set m := Real.exp (-(β * (ej + ek)) / 2) with hm
  set u := Real.exp x with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hj : Real.exp (-(β * ej)) = m * (u ^ 2)⁻¹ := by
    rw [hm, hu, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1; rw [hx]; push_cast; ring
  have hk : Real.exp (-(β * ek)) = m * u ^ 2 := by
    rw [hm, hu, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; rw [hx]; push_cast; ring
  have ht : Real.tanh x = (u - u⁻¹) / (u + u⁻¹) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ← hu, Real.exp_neg, ← hu]
    field_simp
  rw [ht, hj, hk]
  have h1 : u + u⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- one entry of `L[ρ]` in the eigenbasis vanishes -/
lemma bracket_entry_zero (B : Op n q) (hB : Bᴴ = B) (E : QAlgorithms.Qubits (n * q) → ℝ)
    (β σ Z : ℝ) (hσ : 0 < σ) (j k : QAlgorithms.Qubits (n * q)) :
    (∑ a, B j a * ((Z⁻¹ * Real.exp (-(β * E a)) : ℝ) : ℂ) * star (B k a) *
        (I1 β σ (E j - E a) (E k - E a) : ℂ)) +
      (∑ l, star (B l j) * B l k * (I1 β σ (E l - E j) (E l - E k) : ℂ)) *
        ((-Complex.I) * (Complex.I / 2 * (Real.tanh (β * (E j - E k) / 4) : ℂ)) *
            (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) - ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) -
          (1 / 2 : ℂ) * (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) +
            ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ))) = 0 := by
  have hstar : ∀ a b, star (B a b) = B b a := by
    intro a b
    have := congrFun (congrFun hB b) a
    rw [conjTranspose_apply] at this
    exact this
  have hs : (-Complex.I) * (Complex.I / 2 * (Real.tanh (β * (E j - E k) / 4) : ℂ)) *
        (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) - ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) -
      (1 / 2 : ℂ) * (((Z⁻¹ * Real.exp (-(β * E k)) : ℝ) : ℂ) +
        ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) =
      ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ) := by
    have hI2 : ∀ T : ℂ, (-Complex.I) * (Complex.I / 2 * T) = (1 / 2 : ℂ) * T := by
      intro T
      rw [show (-Complex.I) * (Complex.I / 2 * T) = -(Complex.I * Complex.I) / 2 * T by ring,
        Complex.I_mul_I]
      ring
    rw [hI2, ← tanh_scalar β Z (E j) (E k)]
    push_cast
    ring
  rw [hs, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [hstar l j, ← hstar k l]
  have hdb := I1_detailed_balance β σ (E j - E l) (E k - E l) hσ
  rw [show -(E j - E l) = E l - E j by ring, show -(E k - E l) = E l - E k by ring] at hdb
  rw [← hdb]
  have hexp : Real.exp (β * (E j - E l + (E k - E l)) / 2) *
      (Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) = Z⁻¹ * Real.exp (-(β * E l)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have : ((Real.exp (β * (E j - E l + (E k - E l)) / 2) * I1 β σ (E j - E l) (E k - E l) : ℝ) : ℂ) *
      ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ) =
      -(((Z⁻¹ * Real.exp (-(β * E l)) : ℝ) : ℂ) * (I1 β σ (E j - E l) (E k - E l) : ℂ)) := by
    rw [← hexp]; push_cast; ring
  calc B j l * ((Z⁻¹ * Real.exp (-(β * E l)) : ℝ) : ℂ) * star (B k l) *
        (I1 β σ (E j - E l) (E k - E l) : ℂ) +
      B j l * star (B k l) *
        ((Real.exp (β * (E j - E l + (E k - E l)) / 2) * I1 β σ (E j - E l) (E k - E l) : ℝ) : ℂ) *
        ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ)
      = B j l * star (B k l) * (((Z⁻¹ * Real.exp (-(β * E l)) : ℝ) : ℂ) *
          (I1 β σ (E j - E l) (E k - E l) : ℂ) +
        ((Real.exp (β * (E j - E l + (E k - E l)) / 2) * I1 β σ (E j - E l) (E k - E l) : ℝ) : ℂ) *
        ((-(Z⁻¹ * Real.exp (-(β * (E j + E k)) / 2)) : ℝ) : ℂ)) := by ring
    _ = 0 := by rw [this]; ring

/-- **Detailed balance**: `L_{G,a}[ρ_G] = 0` in the eigenbasis of `G`. -/
lemma lindblad_rho_zero (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (A : Op n q) (hB : (star U * A * U)ᴴ = star U * A * U)
    (β σ Z : ℝ) (hβ : 0 ≤ β) (hσ : 0 < σ)
    (hJ : ∀ ν : ℝ, IntegrableOn (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
        Complex.I / 2 * (Real.tanh (β * ν / 4) : ℂ)) :
    lindbladSigma (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A
      (U * diagonal (fun j => ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) * star U) = 0 := by
  set Dp : Op n q := diagonal (fun j => ((Z⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) with hDp
  rw [lindbladSigma_eq, coherent_eig U hU hU' E A β σ hβ hσ _ hJ]
  have hY : star U * (U * Dp * star U) * U = Dp := by
    simp only [Matrix.mul_assoc, unit_cancel U hU, hU, Matrix.mul_one]
  have hdis : matInt (disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A (U * Dp * star U)) =
      U * matInt (innerF U A E β σ Dp) * star U := by
    have : disF (U * diagonal (fun j => (E j : ℂ)) * star U) β σ A (U * Dp * star U) =
        fun ω => U * innerF U A E β σ Dp ω * star U := by
      funext ω; rw [disF_eig U hU hU' E A β σ hσ, hY]
    rw [this, matInt_conj _ _ _ (entInt_innerF U A E β σ hβ hσ Dp)]
  rw [hdis, matInt_innerF U A E β σ hβ hσ Dp]
  set C' : Op n q := Matrix.of (fun j k => Mm U A E β σ j k *
    (Complex.I / 2 * (Real.tanh (β * (E j - E k) / 4) : ℂ))) with hC'
  set T' := matInt (fun ω => ((gammaM β σ ω : ℝ) : ℂ) • (Dm U A E σ ω * Dp * (Dm U A E σ ω)ᴴ))
    with hT'
  have key : (-Complex.I) • (C' * Dp - Dp * C') +
      (T' - (1 / 2 : ℂ) • (Mm U A E β σ * Dp + Dp * Mm U A E β σ)) = 0 := by
    ext j k
    have h0 := bracket_entry_zero (star U * A * U) hB E β σ Z hσ j k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hDp,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hC', Matrix.of_apply, Matrix.zero_apply]
    rw [hT', Tm_apply U A E β σ hβ hσ, Mm_apply U A E β σ hβ hσ]
    simp only [hDp, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination h0
  calc (-Complex.I) • (U * C' * star U * (U * Dp * star U) - U * Dp * star U * (U * C' * star U)) +
        U * (T' - (1 / 2 : ℂ) • (Mm U A E β σ * Dp + Dp * Mm U A E β σ)) * star U
      = U * ((-Complex.I) • (C' * Dp - Dp * C') +
        (T' - (1 / 2 : ℂ) • (Mm U A E β σ * Dp + Dp * Mm U A E β σ))) * star U := by
        simp only [Matrix.mul_assoc, unit_cancel U hU, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

end W54

end SpecPart

section FinalPart

open Matrix MeasureTheory

namespace W54
open StationarityTest

/-- single-qubit Pauli matrices are Hermitian -/
lemma pauli1_star (c : Fin 4) (u v : Bool) : star (pauli1 c u v) = pauli1 c v u := by
  fin_cases c <;> cases u <;> cases v <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

/-- Pauli strings are Hermitian -/
lemma pauli_mat_herm {n q : ℕ} (P : PauliString n q) : (P.mat)ᴴ = P.mat := by
  ext y z
  simp only [conjTranspose_apply, PauliString.mat, Matrix.of_apply]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [star_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  exact pauli1_star _ _ _

/-- the Hamiltonian is Hermitian -/
lemma ham_herm {n q k : ℕ} (Γ : Finset (KLocal n q k)) (h : KLocal n q k → ℝ) :
    (ham Γ h).IsHermitian := by
  unfold ham Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [conjTranspose_smul, pauli_mat_herm]
  congr 1
  simp [Complex.conj_ofReal]

lemma adjointSO_sum {n q : ℕ} {ι : Type*} (s : Finset ι) (L : ι → Op n q → Op n q) (O : Op n q) :
    adjointSO (fun X => ∑ a ∈ s, L a X) O = ∑ a ∈ s, adjointSO (L a) O := by
  ext y z
  simp only [adjointSO, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_sum, trace_sum]

lemma gibbs_eq {n q : ℕ} (U : Op n q) (hU : star U * U = 1) (hU' : U * star U = 1)
    (E : QAlgorithms.Qubits (n * q) → ℝ) (H : Op n q)
    (hHE : H = U * diagonal (fun j => (E j : ℂ)) * star U) (β : ℝ) :
    gibbs β H = U * diagonal (fun j => (((partitionFn β H)⁻¹ * Real.exp (-(β * E j)) : ℝ) : ℂ)) *
      star U := by
  have hexp : NormedSpace.exp ((-(β : ℂ)) • H) =
      U * diagonal (fun j => Complex.exp (-(β : ℂ) * E j)) * star U := by
    rw [hHE, exp_conj_diag U hU hU' E]
  unfold gibbs
  rw [hexp, smul_conj]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    push_cast
    ring_nf
  · simp [diagonal_apply_ne _ hab]

end W54

end FinalPart

open StationarityTest

theorem solution {n q k : ℕ} (Γ : Finset (KLocal n q k)) (h : KLocal n q k → ℝ) {β : ℝ}
    (hβ : 0 < β) (i : Fin n) (O : Op n q) :
    (∀ a ∈ singleSite i, testJump a β O (ham Γ h) (gibbs β (ham Γ h)) = 0) ∧
      testSite i β O (ham Γ h) (gibbs β (ham Γ h)) = 0 := by
  have hH := W54.ham_herm Γ h
  obtain ⟨U, E, hU, hU', hHE⟩ : ∃ (U : Op n q) (E : QAlgorithms.Qubits (n * q) → ℝ),
      star U * U = 1 ∧ U * star U = 1 ∧
        ham Γ h = U * Matrix.diagonal (fun j => (E j : ℂ)) * star U := by
    refine ⟨(hH.eigenvectorUnitary : Op n q), hH.eigenvalues,
      Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _, ?_⟩
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hσ : (0 : ℝ) < β⁻¹ := inv_pos.mpr hβ
  have hJ : ∀ ν : ℝ, MeasureTheory.IntegrableOn (fun t : ℝ => ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν)))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, ((cKernel β t : ℝ) : ℂ) *
        (Complex.exp (Complex.I * t * ν) - Complex.exp (-(Complex.I * t * ν))) =
        Complex.I / 2 * (Real.tanh (β * ν / 4) : ℂ) := fun ν => W54.coh_kernel_integral β ν hβ
  have hint : ∀ (A X : Op n q), W54.EntInt (W54.disF (ham Γ h) β β⁻¹ A X) := by
    intro A X
    rw [hHE]
    exact W54.entInt_disF U hU hU' E A β β⁻¹ hβ.le hσ X
  have hzero : ∀ a : PauliString n q, lindblad (ham Γ h) β a.mat (gibbs β (ham Γ h)) = 0 := by
    intro a
    have hB : Matrix.conjTranspose (star U * a.mat * U) = star U * a.mat * U := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, W54.pauli_mat_herm,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [W54.gibbs_eq U hU hU' E (ham Γ h) hHE β]
    generalize partitionFn β (ham Γ h) = Z
    rw [hHE]
    exact W54.lindblad_rho_zero U hU hU' E a.mat hB β β⁻¹ Z hβ.le hσ hJ
  have hjump : ∀ a : PauliString n q, testJump a β O (ham Γ h) (gibbs β (ham Γ h)) = 0 := by
    intro a
    let N : Op n q →ₗ[ℂ] Op n q :=
      { toFun := lindblad (ham Γ h) β a.mat
        map_add' := fun X Y => W54.lindbladSigma_add _ _ _ _ X Y (hint a.mat)
        map_smul' := fun c X => by
          rw [RingHom.id_apply]
          exact W54.lindbladSigma_smul _ _ _ _ X c }
    have h1 := W54.trace_adjointSO N (gibbs β (ham Γ h)) O
    have h2 : (⇑N : Op n q → Op n q) = lindblad (ham Γ h) β a.mat := rfl
    unfold testJump
    rw [← h2, h1, h2, hzero a, Matrix.mul_zero, Matrix.trace_zero]
  refine ⟨fun a _ => hjump a, ?_⟩
  unfold testSite testSet lindbladSet
  rw [W54.adjointSO_sum, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_eq_zero (fun a _ => hjump a)
