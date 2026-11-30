-- Prove2me | solution 1 for MathlibGap.poisson_summation_progression
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T18:37:36.010096+00:00
-- url     : https://prove2.me/submissions/c79c16a9-c7b3-4610-84ab-fad3157ed7f4

import Mathlib

-- vendored from Solutions.Lib.FourthMoment
section Solutions_Lib_FourthMoment

/-!
Shared definitions for the fourth moment of ζ (Lindelöf milestone 17).

Approximate functional equation (AFE) for `|ζ(1/2+it)|⁴`, with `G(s) = e^{s²}`:

* `gRatio t s = (Γ_ℝ(1/2+s+it) Γ_ℝ(1/2+s−it) / (Γ_ℝ(1/2+it) Γ_ℝ(1/2−it)))²`;
* `Vafe t x = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, parametrised by `s = 1 + iy`;
* `afeTerm t (a, b) = d(a) d(b) (ab)^{-1/2} (b/a)^{it} Vafe t (ab)` for `a, b ≥ 1`, else `0`.

The AFE (`Theorems/Local_M17_afe.lean`) says `|ζ(1/2+it)|⁴ = 2 Σ_{a,b} afeTerm t (a,b) + O(e^{-t})`.
-/

open Complex

namespace P2mLib.FourthMoment

/-- The squared ratio of archimedean factors in the AFE for `|ζ(1/2+it)|⁴`. -/
noncomputable def gRatio (t : ℝ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 / 2 + s + t * I) * Gammaℝ (1 / 2 + s - t * I) /
    (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I))) ^ 2

/-- The AFE weight `V_t(x) = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, with `s = 1 + iy`. -/
noncomputable def Vafe (t x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) *
    (x : ℂ) ^ (-(1 + y * I)) / (1 + y * I)

/-- The AFE term `d(a) d(b) (ab)^{-1/2} (b/a)^{it} V_t(ab)` (zero if `a = 0` or `b = 0`). -/
noncomputable def afeTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      Vafe t ((p.1 : ℝ) * p.2)

/-- The smooth plateau weight: `0` outside `[α, β]`, `1` on `[α + Δ, β − Δ]`. -/
noncomputable def plateau (α β Δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - α) / Δ) * Real.smoothTransition ((β - t) / Δ)


/-! ### Milestone 17 blueprint definitions (`docs/missions/lindelof-m17.md`, Section 2)

`d = σ₀`, `γ` is Euler's constant, `e(x) = e^{2πix}`. Junk values outside the intended domain
are documented on each definition. -/

open scoped ContDiff

/-- `W̄(u) = (1/2√π) ∫_u^∞ e^{-v²/4} dv`, so `W̄(u) = W(e^u)`. -/
noncomputable def Wbar (u : ℝ) : ℝ :=
  1 / (2 * Real.sqrt Real.pi) * ∫ v in Set.Ioi u, Real.exp (-v ^ 2 / 4)

/-- The `t`-free cutoff `W(y) = (1/2√π) ∫_{log y}^∞ e^{-v²/4} dv = (1/2πi) ∫_{(1)} e^{s²} y^{-s} ds/s`
for `y > 0`. Junk for `y ≤ 0`: `W(y) = W(|y|)` since `Real.log` is even, and `W(0) = 1/2`. -/
noncomputable def Wcut (y : ℝ) : ℝ := Wbar (Real.log y)

/-- Smooth hyperbola weight `ρ(u) = sT(1/2 − log u / (2 log 2))`: `ρ(u) + ρ(1/u) = 1`,
`ρ = 1` on `(0, 1/2]`, `ρ = 0` on `[2, ∞)`. Junk for `u ≤ 0` (`ρ(0) = 1/2`). -/
noncomputable def rho (u : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.log u / (2 * Real.log 2))

/-- Ramanujan sum `c_l(h) = Σ_{d ∣ (l,h)} d μ(l/d)`. At `l = 0` it is `0` (`μ 0 = 0`). -/
def ramanujanSum (l h : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd l h).divisors, (d : ℤ) * ArithmeticFunction.moebius (l / d)

/-- Shifted divisor main term
`Λ_h(x,y) = Σ_{l≥1} c_l(h) l^{-2} (log x + 2γ − 2 log l)(log y + 2γ − 2 log l)`, for `h ≥ 1`,
`x, y > 0`. The `l = 0` summand is `0` (division by `0`). -/
noncomputable def LambdaH (h : ℕ) (x y : ℝ) : ℝ :=
  ∑' l : ℕ, (ramanujanSum l h : ℝ) / (l : ℝ) ^ 2 *
    (Real.log x + 2 * Real.eulerMascheroniConstant - 2 * Real.log l) *
    (Real.log y + 2 * Real.eulerMascheroniConstant - 2 * Real.log l)

/-- Kloosterman sum `S(m,n;c) = Σ_{x ∈ (ℤ/c)ˣ} e((mx + n x̄)/c)` for `c ≥ 1`, written exactly as in
the platform lemmas `ZMod.norm_kloosterman_sum_pow_four_le` and `ZMod.kloosterman_sum_crt`. -/
noncomputable def kloosterman (m n : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m : ZMod c) * (x : ZMod c) + (n : ZMod c) * (x : ZMod c)⁻¹)

/-- Squarefull part `sq(c) = Π_{p² ∣ c} p^{v_p(c)}` (`sq 0 = 1`). -/
def sqPart (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p), p ^ c.factorization p

/-- `κ(c) = 3^{ω(c)/4} sq(c)^{1/4}`, the loss factor in the Kloosterman bound. -/
noncomputable def kappa (c : ℕ) : ℝ :=
  (3 : ℝ) ^ ((c.primeFactors.card : ℝ) / 4) * (sqPart c : ℝ) ^ (1 / 4 : ℝ)

/-- `w` is a weight on `[T, 4T]` at derivative scale `U`: `C^∞`, `supp w ⊆ [T, 4T]`, and
`|w^{(j)}(t)| ≤ K_j U^{-j}` for all `j, t`. -/
def IsWeight (T U : ℝ) (K : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ Function.support w ⊆ Set.Icc T (4 * T) ∧
    ∀ (j : ℕ) (t : ℝ), |iteratedDeriv j w t| ≤ K j / U ^ j

/-- Term of `𝒜_W`: `d(a) d(b) (ab)^{-1/2} (b/a)^{it} W(4π²ab/t²)` (zero if `a = 0` or `b = 0`);
`afeTerm` with `V_t(ab)` replaced by `W(ab/τ²)`, `τ = t/2π`. -/
noncomputable def awTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      (Wcut (4 * Real.pi ^ 2 * ((p.1 : ℝ) * p.2) / t ^ 2) : ℂ)

/-- `𝒜_W(t) = Σ_{a,b≥1} d(a) d(b) (ab)^{-1/2} (b/a)^{it} W(4π²ab/t²)`. -/
noncomputable def AW (t : ℝ) : ℂ := ∑' p, awTerm t p

/-- Diagonal `𝒟(t) = Σ_{n≥1} d(n)² n^{-1} W(4π²n²/t²)` (the `n = 0` summand is `0`). -/
noncomputable def Ddiag (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n *
    Wcut (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 / t ^ 2)

/-- Off-diagonal kernel `(x(x+h))^{-1/2} (1 + h/x)^{iεt} W(4π²x(x+h)/t²)`, for `h ≥ 1`, `ε = ±1`,
`x > 0`. -/
noncomputable def offKernel (h : ℕ) (ε x t : ℝ) : ℂ :=
  1 / (Real.sqrt (x * (x + h)) : ℂ) * ((1 + h / x : ℝ) : ℂ) ^ ((ε * t : ℝ) * I) *
    (Wcut (4 * Real.pi ^ 2 * (x * (x + h)) / t ^ 2) : ℂ)

/-- `F^ε_{w,h}(x) = (x(x+h))^{-1/2} ∫ w(t) (1 + h/x)^{iεt} W(4π²x(x+h)/t²) dt`. -/
noncomputable def Foff (w : ℝ → ℝ) (h : ℕ) (ε x : ℝ) : ℂ :=
  ∫ t : ℝ, (w t : ℂ) * offKernel h ε x t

/-- Term `(h, n)` of `Off(w)`: `d(n) d(n+h) (F^+_{w,h}(n) + F^-_{w,h}(n))`, zero if `h = 0` or
`n = 0`. -/
noncomputable def offTerm (w : ℝ → ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 (p.2 + p.1) : ℕ) : ℂ) *
      (Foff w p.1 1 p.2 + Foff w p.1 (-1) p.2)

/-- `Off(w) = Σ_{h≥1} Σ_{ε=±} Σ_{n≥1} d(n) d(n+h) F^ε_{w,h}(n)`, summed over pairs `(h, n)`. -/
noncomputable def Off (w : ℝ → ℝ) : ℂ := ∑' p, offTerm w p

/-- Term `h` of `MT_off(w)`: `Σ_{ε=±} ∫_0^∞ F^ε_{w,h}(x) Λ_h(x, x+h) dx`, zero if `h = 0`. -/
noncomputable def mtOffTerm (w : ℝ → ℝ) (h : ℕ) : ℂ :=
  if h = 0 then 0 else
    ∫ x in Set.Ioi (0 : ℝ), (Foff w h 1 x + Foff w h (-1) x) * (LambdaH h x (x + h) : ℂ)

/-- `MT_off(w) = Σ_{h≥1} Σ_{ε=±} ∫_0^∞ F^ε_{w,h}(x) Λ_h(x, x+h) dx`. -/
noncomputable def MToff (w : ℝ → ℝ) : ℂ := ∑' h, mtOffTerm w h

/-- Statement helper for C4, C5: `I^{ε,e}_h(a,t) = ∫_0^∞ x^{e₁a} (x+h)^{e₂a} (x(x+h))^{-1/2}
(1 + h/x)^{iεt} W(4π²x(x+h)/t²) dx`. -/
noncomputable def mbI (h : ℕ) (ε : ℝ) (e₁ e₂ : ℕ) (a : ℂ) (t : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((e₁ : ℂ) * a) * ((x + h : ℝ) : ℂ) ^ ((e₂ : ℂ) * a) *
    offKernel h ε x t

/-- Statement helper for C5: `λ^e_h(a) = Σ_{l≥1} c_l(h) l^{-2} (e^{2γ} l^{-2})^{(e₁+e₂)a}`
(the `l = 0` summand is `0`). -/
noncomputable def lamE (h e₁ e₂ : ℕ) (a : ℂ) : ℂ :=
  ∑' l : ℕ, (ramanujanSum l h : ℂ) / (l : ℂ) ^ 2 *
    ((Real.exp (2 * Real.eulerMascheroniConstant) / (l : ℝ) ^ 2 : ℝ) : ℂ) ^
      (((e₁ + e₂ : ℕ) : ℂ) * a)

/-- Statement helper for C6: `Φ_H(t) = Σ_{1≤h≤H} Σ_{ε=±} ∫_0^∞ (x(x+h))^{-1/2} (1+h/x)^{iεt}
W(4π²x(x+h)/t²) Λ_h(x, x+h) dx`. -/
noncomputable def PhiOff (H t : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∫ x in Set.Ioi (0 : ℝ),
    (offKernel h 1 x t + offKernel h (-1) x t) * (LambdaH h x (x + h) : ℂ)

/-- Dyadic partition (A8(a)): `ψ_k(t) = η(t/2^{k+1}) − η(t/2^k)` with `η(t) = sT(2 − t)`. -/
noncomputable def dyadicPsi (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t / 2 ^ (k + 1)) - Real.smoothTransition (2 - t / 2 ^ k)

end P2mLib.FourthMoment

end Solutions_Lib_FourthMoment

-- vendored from Solutions.Lib.M17.B3
section Solutions_Lib_M17_B3

open Complex P2mLib.FourthMoment
open scoped ContDiff FourierTransform
open MeasureTheory

namespace M17B3

/-- `‖𝓕 φ ξ‖ ≤ ‖φ‖₁`. -/
lemma norm_fourier_le (φ : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 φ ξ‖ ≤ ∫ x, ‖φ x‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext x; simp

/-- `𝓕 φ' ξ = 2πiξ 𝓕 φ ξ` for `C¹` compactly supported `φ`. -/
lemma fourier_deriv_eq (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ξ : ℝ) :
    𝓕 (deriv φ) ξ = (2 * Real.pi * I * ξ) * 𝓕 φ ξ := by
  have h := Real.fourier_deriv (f := φ) (hφ.continuous.integrable_of_hasCompactSupport hc)
    (hφ.differentiable one_ne_zero)
    ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv)
  rw [h]; simp [smul_eq_mul]

/-- `‖𝓕 φ ξ‖ ≤ ‖φ''‖₁ / (2πξ)²` for `C²` compactly supported `φ` and `ξ ≠ 0`. -/
lemma norm_fourier_le_deriv2 (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (ξ : ℝ) (hξ : ξ ≠ 0) :
    ‖𝓕 φ ξ‖ ≤ (∫ x : ℝ, ‖iteratedDeriv 2 φ x‖) / (2 * Real.pi * ξ) ^ 2 := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv (n := 1).mp hφ).2.2
  have e : 𝓕 (iteratedDeriv 2 φ) ξ = (2 * Real.pi * I * ξ) ^ 2 * 𝓕 φ ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, fourier_deriv_eq _ hd hc.deriv,
      fourier_deriv_eq _ h1 hc]
    ring
  have hpos : 0 < (2 * Real.pi * ξ) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have hn : ‖𝓕 (iteratedDeriv 2 φ) ξ‖ = (2 * Real.pi * ξ) ^ 2 * ‖𝓕 φ ξ‖ := by
    rw [e, norm_mul, norm_pow]
    congr 1
    simp [Real.pi_pos.le, abs_of_nonneg]
    rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  rw [mul_comm, ← hn]
  exact norm_fourier_le _ _

/-- Fourier decay `O(|ξ|^{-2})` for `C²` compactly supported functions. -/
lemma fourier_isBigO (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (𝓕 φ) =O[Filter.cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((∫ x, ‖iteratedDeriv 2 φ x‖) / (2 * Real.pi) ^ 2) ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with ξ hξ
  have hξ : ξ ≠ 0 := hξ
  refine (norm_fourier_le_deriv2 φ hφ hc ξ hξ).trans (le_of_eq ?_)
  have hI : 0 ≤ ∫ x, ‖iteratedDeriv 2 φ x‖ := integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _),
    Real.rpow_two, sq_abs]
  field_simp

lemma isBigO_of_compact (φ : ℝ → ℂ) (hc : HasCompactSupport φ) :
    φ =O[Filter.cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [hc.compl_mem_cocompact] with x hx
  rw [image_eq_zero_of_notMem_tsupport hx]; simp

/-- Fourier transform of `y ↦ φ(q y)`. -/
lemma fourier_comp_mul (φ : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (ξ : ℝ) :
    𝓕 (fun y => φ (q * y)) ξ = (1 / q : ℂ) * 𝓕 φ (ξ / q) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun y => cexp (↑(-2 * Real.pi * y * (ξ / q)) * I) • φ y with hg
  have h1 : (fun v : ℝ => cexp (↑(-2 * Real.pi * v * ξ) * I) • φ (q * v)) =
      fun v => g (q * v) := by
    ext v; simp only [hg]; congr 4; field_simp
  rw [h1, Measure.integral_comp_mul_left g q, abs_of_pos (inv_pos.mpr hq)]
  simp [Complex.real_smul, div_eq_inv_mul]

/-- Summability of `v ↦ 𝓕 φ (v/q)` and Poisson in a residue class. -/
lemma poisson_class (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (q : ℕ) [NeZero q] (k₀ : ℤ) :
    ∑' n : ℤ, φ (k₀ + q * n) =
      1 / (q : ℂ) * ∑' v : ℤ, 𝓕 φ ((v : ℝ) / q) * ZMod.stdAddChar (((v * k₀ : ℤ)) : ZMod q) := by
  have hq : (0 : ℝ) < q := by have := NeZero.ne q; positivity
  set f : ℝ → ℂ := fun y => φ (q * y) with hf
  have hfc : ContDiff ℝ 2 f := hφ.comp (contDiff_const.mul contDiff_id)
  have hfs : HasCompactSupport f := by
    simpa [hf, smul_eq_mul] using hc.comp_smul (c := (q : ℝ)) hq.ne'
  have P := Real.tsum_eq_tsum_fourier_of_rpow_decay hfc.continuous one_lt_two
    (isBigO_of_compact f hfs) (fourier_isBigO f hfc hfs) ((k₀ : ℝ) / q)
  have lhs : ∀ n : ℤ, f ((k₀ : ℝ) / q + n) = φ (k₀ + q * n) := by
    intro n; simp only [hf]; congr 1; field_simp
  simp_rw [lhs] at P
  rw [P, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [hf, fourier_comp_mul φ q hq, fourier_coe_apply, ZMod.stdAddChar_coe]
  have : cexp (2 * ↑Real.pi * I * ↑v * ↑(↑k₀ / (q : ℝ)) / ↑(1 : ℝ)) =
      cexp (2 * ↑Real.pi * I * ↑(v * k₀) / ↑q) := by
    congr 1; push_cast; field_simp
  rw [this, Complex.ofReal_natCast]; ring

lemma summable_fourier (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (q : ℕ) [NeZero q] : Summable (fun v : ℤ => 𝓕 φ ((v : ℝ) / q)) := by
  have hq : (0 : ℝ) < q := by have := NeZero.ne q; positivity
  set f : ℝ → ℂ := fun y => φ (q * y) with hf
  have hfc : ContDiff ℝ 2 f := hφ.comp (contDiff_const.mul contDiff_id)
  have hfs : HasCompactSupport f := by
    simpa [hf, smul_eq_mul] using hc.comp_smul (c := (q : ℝ)) hq.ne'
  have hs : Summable fun n : ℤ => 𝓕 f n := summable_of_isBigO
    (Real.summable_abs_int_rpow one_lt_two)
    ((fourier_isBigO f hfc hfs).comp_tendsto Int.tendsto_coe_cofinite)
  refine (hs.mul_left (q : ℂ)).congr fun v => ?_
  simp only [hf]
  rw [fourier_comp_mul φ q hq, Complex.ofReal_natCast]
  have : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

/-- Poisson summation over the residue class `k ≡ k₀ (mod q)`. -/
lemma poisson_progression (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (q : ℕ) [NeZero q] (k₀ : ℤ) :
    ∑' k : ℤ, (if (k : ZMod q) = (k₀ : ZMod q) then φ k else 0) =
      1 / (q : ℂ) * ∑' v : ℤ, 𝓕 φ ((v : ℝ) / q) * ZMod.stdAddChar (((v * k₀ : ℤ)) : ZMod q) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hinj : Function.Injective (fun n : ℤ => k₀ + q * n) := by
    intro a b h; exact mul_left_cancel₀ hq (add_left_cancel h)
  rw [← poisson_class φ hφ hφc q k₀, ← hinj.tsum_eq]
  · refine tsum_congr fun n => ?_
    simp
  · intro k hk
    have hk' : (k : ZMod q) = (k₀ : ZMod q) := by
      by_contra h; exact hk (by simp [h])
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hk'.symm
    exact ⟨n, by simp only; linarith⟩

/-- Twisted Poisson summation for a `q`-periodic `χ`. -/
lemma poisson_twisted (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (q : ℕ) [NeZero q] (χ : ZMod q → ℂ) :
    ∑' m : ℤ, φ m * χ (m : ZMod q) =
      1 / (q : ℂ) * ∑' u : ℤ, 𝓕 φ ((u : ℝ) / q) *
        ∑ x : ZMod q, χ x * ZMod.stdAddChar ((u : ZMod q) * x) := by
  have part1 := poisson_progression φ hφ hφc q
  have hfin : (Function.support (fun m : ℤ => φ m)).Finite := by
    have h := Int.tendsto_coe_cofinite.eventually hφc.compl_mem_cocompact
    refine (Filter.eventually_cofinite.mp h).subset fun m hm => ?_
    simp only [Set.mem_ofPred_eq, not_not]
    exact subset_tsupport _ hm
  have hsplit : ∀ m : ℤ, φ m * χ (m : ZMod q) =
      ∑ x : ZMod q, χ x * (if (m : ZMod q) = (((x.val : ℤ)) : ZMod q) then φ m else 0) := by
    intro m
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]; simp [mul_comm]
  simp_rw [hsplit]
  have hnorm : ∀ x : ZMod q, ‖ZMod.stdAddChar x‖ = 1 := fun x => by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [Summable.tsum_finsetSum]
  · have hG : ∀ x : ZMod q, ∑' m : ℤ, χ x *
        (if (m : ZMod q) = (((x.val : ℤ)) : ZMod q) then φ m else 0) =
        ∑' v : ℤ, 1 / (q : ℂ) * (𝓕 φ ((v : ℝ) / q) * (χ x * ZMod.stdAddChar ((v : ZMod q) * x))) := by
      intro x
      rw [tsum_mul_left, part1, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun v => ?_
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    simp_rw [hG]
    rw [← Summable.tsum_finsetSum, ← tsum_mul_left]
    · refine tsum_congr fun v => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    · intro x _
      refine Summable.of_norm_bounded
        (((summable_fourier φ hφ hφc q).norm).mul_left (‖1 / (q : ℂ)‖ * ‖χ x‖)) fun v => ?_
      rw [norm_mul, norm_mul, norm_mul, hnorm]; apply le_of_eq; ring
  · intro x _
    refine summable_of_hasFiniteSupport (hfin.subset fun m hm => ?_)
    by_contra h
    exact hm (by simp [Function.notMem_support.mp h])

end M17B3

namespace P2mLib.M17

open M17B3 in
open FourierTransform in
/-- B3: Poisson summation in a residue class mod `q`, its twisted form for `q`-periodic `χ`, and
the two bounds on `φ̂` (the second for `ξ ≠ 0`). `e(x/q)` is written `ZMod.stdAddChar`. -/
theorem m17_B3_poisson_progression (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (q : ℕ) [NeZero q] :
    (∀ k₀ : ℤ, ∑' k : ℤ, (if (k : ZMod q) = (k₀ : ZMod q) then φ k else 0) =
      1 / (q : ℂ) * ∑' v : ℤ, 𝓕 φ ((v : ℝ) / q) * ZMod.stdAddChar (((v * k₀ : ℤ)) : ZMod q)) ∧
    (∀ χ : ZMod q → ℂ, ∑' m : ℤ, φ m * χ (m : ZMod q) =
      1 / (q : ℂ) * ∑' u : ℤ, 𝓕 φ ((u : ℝ) / q) *
        ∑ x : ZMod q, χ x * ZMod.stdAddChar ((u : ZMod q) * x)) ∧
    (∀ ξ : ℝ, ‖𝓕 φ ξ‖ ≤ ∫ x : ℝ, ‖φ x‖) ∧
    (∀ ξ : ℝ, ξ ≠ 0 → ‖𝓕 φ ξ‖ ≤ (∫ x : ℝ, ‖iteratedDeriv 2 φ x‖) / (2 * Real.pi * ξ) ^ 2) :=
  ⟨poisson_progression φ hφ hφc q, poisson_twisted φ hφ hφc q, fun ξ => norm_fourier_le φ ξ,
    fun ξ hξ => norm_fourier_le_deriv2 φ hφ hφc ξ hξ⟩

end P2mLib.M17

end Solutions_Lib_M17_B3

open scoped FourierTransform

/-- Poisson summation in a residue class, from the M17 B3 Lib module. -/
theorem solution (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (q : ℕ) [NeZero q] :
    (∀ k₀ : ℤ, ∑' k : ℤ, (if (k : ZMod q) = (k₀ : ZMod q) then φ k else 0) =
      1 / (q : ℂ) * ∑' v : ℤ, 𝓕 φ ((v : ℝ) / q) * ZMod.stdAddChar (((v * k₀ : ℤ)) : ZMod q)) ∧
    (∀ χ : ZMod q → ℂ, ∑' m : ℤ, φ m * χ (m : ZMod q) =
      1 / (q : ℂ) * ∑' u : ℤ, 𝓕 φ ((u : ℝ) / q) *
        ∑ x : ZMod q, χ x * ZMod.stdAddChar ((u : ZMod q) * x)) ∧
    (∀ ξ : ℝ, ‖𝓕 φ ξ‖ ≤ ∫ x : ℝ, ‖φ x‖) ∧
    (∀ ξ : ℝ, ξ ≠ 0 → ‖𝓕 φ ξ‖ ≤ (∫ x : ℝ, ‖iteratedDeriv 2 φ x‖) / (2 * Real.pi * ξ) ^ 2) :=
  P2mLib.M17.m17_B3_poisson_progression φ hφ hφc q
