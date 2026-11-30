-- Prove2me | solution 1 for MathlibGap.norm_kloosterman_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T18:56:53.648551+00:00
-- url     : https://prove2.me/submissions/6d84f48c-f6e0-49ca-a41c-7910cafb432f

import Mathlib
import Theorems.hex_5a.hex_b3.Thm_ZMod_kloosterman_sum_crt
import Theorems.hex_7d.hex_54.Thm_ZMod_norm_kloosterman_sum_pow_four_le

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

-- vendored from Solutions.Lib.M17.Common
section Solutions_Lib_M17_Common

/-! Shared M17 helpers: facts about `rho` and `smoothTransition`, `kappa ≥ 0`, and the B2 sum
`Bsum`. The Stage 1 theorems live in the sibling modules `Solutions.Lib.M17.<id>`, all in
namespace `P2mLib.M17`. -/

open Complex P2mLib.FourthMoment
open scoped ContDiff

namespace P2mLib.M17

/-- `sT(x) + sT(1 - x) = 1`. -/
theorem smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  have h := Real.smoothTransition.pos_denom x
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    div_self h.ne']

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := Real.smoothTransition.nonneg _

theorem rho_le_one (u : ℝ) : rho u ≤ 1 := Real.smoothTransition.le_one _

/-- `ρ = 1` on `(0, 1/2]`. -/
theorem rho_eq_one {u : ℝ} (hu : 0 < u) (h : u ≤ 1 / 2) : rho u = 1 := by
  unfold rho
  apply Real.smoothTransition.one_of_one_le
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log u ≤ -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_le_log hu (by norm_num; linarith)
  have : Real.log u / (2 * Real.log 2) ≤ -1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- `ρ = 0` on `[2, ∞)`. -/
theorem rho_eq_zero {u : ℝ} (h : 2 ≤ u) : rho u = 0 := by
  unfold rho
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) h
  have : 1 / 2 ≤ Real.log u / (2 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- `ρ` is antitone on `(0, ∞)`. -/
theorem rho_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : rho v ≤ rho u := by
  unfold rho
  apply Real.smoothTransition.monotone
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := div_le_div_of_nonneg_right (Real.log_le_log hu huv) (by positivity : 0 ≤ 2 * Real.log 2)
  linarith

/-- `ρ(u) + ρ(1/u) = 1`. -/
theorem rho_add_rho_inv (u : ℝ) : rho u + rho u⁻¹ = 1 := by
  unfold rho
  rw [Real.log_inv]
  convert smoothTransition_add_one_sub (1 / 2 - Real.log u / (2 * Real.log 2)) using 3
  ring

/-- Every derivative of `smoothTransition` is bounded: it is continuous, and locally constant
off `[0, 1]`. -/
lemma smoothTransition_iteratedDeriv_bounded (j : ℕ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv j Real.smoothTransition x| ≤ M := by
  have hc : Continuous (iteratedDeriv j Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv j (mod_cast le_top)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M₀ 1, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.norm_eq_abs _ ▸ hM₀ x ⟨hx, hx1⟩).trans (le_max_left _ _)
  · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
    split_ifs <;> simp

lemma kappa_nonneg (c : ℕ) : 0 ≤ kappa c := by
  unfold kappa; positivity

/-- The B2 sum `Σ_{1 ≤ k ≤ 2Z} ρ(k²/Z)/k`. -/
noncomputable def Bsum (Z : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊2 * Z⌋₊, rho ((k : ℝ) ^ 2 / Z) / k

end P2mLib.M17

end Solutions_Lib_M17_Common

-- vendored from Solutions.Lib.M17.B4
section Solutions_Lib_M17_B4

/-!
B4: `|S(m,n;c)| ≤ κ(c) c^{3/4} (m,n,c)^{1/4}` for every modulus `c ≥ 1`.

Induction over the factorisation of `c` (`Nat.recOnPosPrimePosCoprime`): coprime moduli split by
`ZMod.kloosterman_sum_crt`, primes use `ZMod.norm_kloosterman_sum_pow_four_le` or a Ramanujan sum,
higher prime powers the trivial bound `|S| ≤ φ(c)`.
-/

open Complex P2mLib.FourthMoment
open P2mLib.M17

namespace M17B4

/-- Sum over the units of `ZMod p` = sum over all residues minus the value at `0`. -/
lemma sum_units_eq (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ x : (ZMod p)ˣ, f x = ∑ y, f y - f 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), add_sub_cancel_left]
  refine Finset.sum_bij (fun x _ => (x : ZMod p)) (fun x _ => by simp)
    (fun x _ y _ h => Units.ext h)
    (fun y hy => ⟨Units.mk0 y (Finset.ne_of_mem_erase hy), Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Trivial bound `|S(m,n;c)| ≤ c`. -/
lemma norm_kloosterman_le (c : ℕ) [NeZero c] (m n : ℤ) : ‖kloosterman m n c‖ ≤ c := by
  unfold kloosterman
  refine (norm_sum_le _ _).trans ?_
  simp only [AddChar.norm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [ZMod.card_units_eq_totient]
  exact_mod_cast Nat.totient_le c

/-- `S(m,n;c) = S(n,m;c)` (substitute `x ↦ x⁻¹`). -/
lemma kloosterman_comm (c : ℕ) [NeZero c] (m n : ℤ) : kloosterman m n c = kloosterman n m c := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun x => ?_)
  rw [Equiv.inv_apply, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv, add_comm]

/-- Ramanujan sum at a prime: `S(m,n;p) = -1` when `p ∤ m`, `p ∣ n`. -/
lemma kloosterman_prime_of_dvd (p : ℕ) [Fact p.Prime] (m n : ℤ) (hm : (m : ZMod p) ≠ 0)
    (hn : (n : ZMod p) = 0) : kloosterman m n p = -1 := by
  unfold kloosterman
  simp only [hn, zero_mul, add_zero]
  rw [sum_units_eq p (fun y => ZMod.stdAddChar ((m : ZMod p) * y))]
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (m : ZMod p)
    (ZMod.isPrimitive_stdAddChar p)
  simp only [mul_comm _ (m : ZMod p)] at h
  rw [h, if_neg hm]
  simp

/-- `sq` is multiplicative over coprime arguments. -/
lemma sqPart_mul {a b : ℕ} (hab : a.Coprime b) : sqPart (a * b) = sqPart a * sqPart b := by
  have key : ∀ {a b : ℕ}, a.Coprime b → ∀ p ∈ a.primeFactors,
      (a * b).factorization p = a.factorization p := by
    intro a b hab p hp
    rw [Nat.factorization_mul_apply_of_coprime hab]
    have : p ∉ b.primeFactors := Finset.disjoint_left.mp hab.disjoint_primeFactors hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at this
    omega
  unfold sqPart
  rw [hab.primeFactors_mul, Finset.filter_union, Finset.prod_union
    (Finset.disjoint_filter_filter hab.disjoint_primeFactors)]
  congr 1
  · rw [Finset.filter_congr (fun p hp => by rw [key hab p hp])]
    exact Finset.prod_congr rfl (fun p hp => by rw [key hab p (Finset.mem_filter.1 hp).1])
  · rw [mul_comm a b] at *
    rw [Finset.filter_congr (fun p hp => by rw [key hab.symm p hp])]
    exact Finset.prod_congr rfl (fun p hp => by rw [key hab.symm p (Finset.mem_filter.1 hp).1])

/-- `ω(c₁c₂) = ω(c₁) + ω(c₂)` and `sq(c₁c₂) = sq(c₁) sq(c₂)` give `κ(c₁c₂) = κ(c₁)κ(c₂)`. -/
lemma kappa_mul {a b : ℕ} (hab : a.Coprime b) : kappa (a * b) = kappa a * kappa b := by
  unfold kappa
  rw [hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
    sqPart_mul hab, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Nat.cast_add,
    add_div, Real.rpow_add (by norm_num)]
  ring

/-- `κ(p) = 3^{1/4}`, `κ(p^k) = 3^{1/4} p^{k/4}` for `k ≥ 2`. -/
lemma kappa_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    kappa (p ^ k) = (3 : ℝ) ^ (1 / 4 : ℝ) * (if 2 ≤ k then ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) else 1) := by
  unfold kappa sqPart
  rw [Nat.primeFactors_prime_pow hk.ne' hp, Nat.factorization_pow, Finset.filter_singleton]
  simp only [Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
  split_ifs <;> simp [hp.factorization_self]

/-- The gcd factor is unchanged by a twist with a unit `α` modulo `c` (`α c' + β c = 1`). -/
lemma gcd_twist {c c' : ℕ} {α β : ℤ} (h : α * c' + β * c = 1) (m n : ℤ) :
    Nat.gcd (Int.gcd (α * m) (α * n)) c = Nat.gcd (Int.gcd m n) c := by
  have hα : Int.gcd α c = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (show IsCoprime α (c : ℤ) from ⟨c', β, by linarith⟩)
  rw [Int.gcd_mul_left, Nat.Coprime.gcd_mul_left_cancel _ (show Nat.Coprime α.natAbs c from hα)]

/-- The bound at a prime: `|S(m,n;p)| ≤ 3^{1/4} p^{3/4} (m,n,p)^{1/4}`. -/
lemma bound_prime (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    ‖kloosterman m n p‖ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) *
      (Nat.gcd (Int.gcd m n) p : ℝ) ^ (1 / 4 : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hg : (1 : ℝ) ≤ (Nat.gcd (Int.gcd m n) p : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_right _ hp.pos) (by norm_num)
  have hp34 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num)
  by_cases hm : (m : ZMod p) = 0 <;> by_cases hn : (n : ZMod p) = 0
  · -- `p ∣ m, n`: trivial bound `p = p^{3/4} p^{1/4}` and `(m,n,p) = p`.
    have hdvd : p ∣ Int.gcd m n := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hm hn
      exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hm hn)
    rw [Nat.gcd_eq_right hdvd]
    have : (p : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hp0]; norm_num
    calc ‖kloosterman m n p‖ ≤ p := norm_kloosterman_le p m n
      _ = 1 * (p : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by rw [one_mul, ← this]
      _ ≤ _ := by gcongr
  · -- `p ∣ m` only: Ramanujan sum.
    rw [kloosterman_comm, kloosterman_prime_of_dvd p n m hn hm, norm_neg, norm_one]
    nlinarith [mul_le_mul h3 hp34 zero_le_one (by positivity)]
  · rw [kloosterman_prime_of_dvd p m n hm hn, norm_neg, norm_one]
    nlinarith [mul_le_mul h3 hp34 zero_le_one (by positivity)]
  · -- Kloosterman: `|S|⁴ ≤ 3p³`.
    have h4 : ‖kloosterman m n p‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 :=
      ZMod.norm_kloosterman_sum_pow_four_le p hm hn
    have : ‖kloosterman m n p‖ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
      have e : (3 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) = (3 * (p : ℝ) ^ 3) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hp0.le]
        norm_num
      rw [e, ← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (by norm_num : (0 : ℝ) < 4),
        ← Real.rpow_mul (by positivity)]
      norm_num
      exact_mod_cast h4
    calc ‖kloosterman m n p‖ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) * 1 := by
          rw [mul_one]; exact this
      _ ≤ _ := by gcongr

/-- The bound at a prime power. -/
lemma bound_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) [NeZero (p ^ k)] (m n : ℤ) :
    ‖kloosterman m n (p ^ k)‖ ≤ kappa (p ^ k) * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (Nat.gcd (Int.gcd m n) (p ^ k) : ℝ) ^ (1 / 4 : ℝ) := by
  rw [kappa_prime_pow hp hk]
  split_ifs with hk2
  · -- `k ≥ 2`: trivial bound `p^k = (p^k)^{1/4} (p^k)^{3/4}`.
    have hP : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hg : (1 : ℝ) ≤ (Nat.gcd (Int.gcd m n) (p ^ k) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos k))
        (by norm_num)
    have e : ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) = ((p ^ k : ℕ) : ℝ) := by
      rw [← Real.rpow_add hP]; norm_num
    calc ‖kloosterman m n (p ^ k)‖ ≤ ((p ^ k : ℕ) : ℝ) := norm_kloosterman_le _ m n
      _ = 1 * ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * 1 := by
          rw [one_mul, mul_one, e]
      _ ≤ _ := by gcongr
  · obtain rfl : k = 1 := by omega
    have : Fact p.Prime := ⟨hp⟩
    simpa only [pow_one, mul_one] using bound_prime p m n

/-- The bound is multiplicative over coprime moduli. -/
lemma bound_mul (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b)
    (iha : ∀ [NeZero a] (m n : ℤ), ‖kloosterman m n a‖ ≤
      kappa a * (a : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) a : ℝ) ^ (1 / 4 : ℝ))
    (ihb : ∀ [NeZero b] (m n : ℤ), ‖kloosterman m n b‖ ≤
      kappa b * (b : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) b : ℝ) ^ (1 / 4 : ℝ))
    [NeZero (a * b)] (m n : ℤ) :
    ‖kloosterman m n (a * b)‖ ≤ kappa (a * b) * ((a * b : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (Nat.gcd (Int.gcd m n) (a * b) : ℝ) ^ (1 / 4 : ℝ) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  obtain ⟨u, v, huv⟩ : IsCoprime (b : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr hab.symm
  have hcrt : kloosterman m n (a * b) =
      kloosterman (u * m) (u * n) a * kloosterman (v * m) (v * n) b :=
    ZMod.kloosterman_sum_crt (by linarith) m n
  have h1 := iha (u * m) (u * n)
  have h2 := ihb (v * m) (v * n)
  rw [gcd_twist (c' := b) (β := v) (by linarith)] at h1
  rw [gcd_twist (c' := a) (β := u) (by linarith)] at h2
  rw [hcrt, norm_mul, kappa_mul hab, Nat.Coprime.gcd_mul _ hab]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  calc ‖kloosterman (u * m) (u * n) a‖ * ‖kloosterman (v * m) (v * n) b‖
      ≤ (kappa a * (a : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) a : ℝ) ^ (1 / 4 : ℝ)) *
        (kappa b * (b : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) b : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by have := kappa_nonneg a; positivity)
    _ = _ := by ring

end M17B4

namespace P2mLib.M17

open M17B4 in
/-- B4: Kloosterman sums to any modulus, `|S(m,n;c)| ≤ κ(c) c^{3/4} (m,n,c)^{1/4}`. -/
theorem m17_B4_kloosterman_bound (c : ℕ) [NeZero c] (m n : ℤ) :
    ‖kloosterman m n c‖ ≤
      kappa c * (c : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) c : ℝ) ^ (1 / 4 : ℝ) := by
  revert m n
  refine Nat.recOnPosPrimePosCoprime (motive := fun c => ∀ [NeZero c] (m n : ℤ), ‖kloosterman m n c‖ ≤
      kappa c * (c : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) c : ℝ) ^ (1 / 4 : ℝ))
    ?_ ?_ ?_ ?_ c
  · intro p k hp hk _ m n
    exact bound_prime_pow p k hp hk m n
  · intro h
    exact absurd rfl h.ne
  · intro _ m n
    refine (norm_kloosterman_le 1 m n).trans ?_
    simp [kappa, sqPart]
  · intro a b ha hb hab iha ihb _ m n
    exact bound_mul a b ha hb hab iha ihb m n

end P2mLib.M17

end Solutions_Lib_M17_B4

/-- Kloosterman bound for every modulus, from the M17 B4 Lib module. -/
theorem solution (c : ℕ) [NeZero c] (m n : ℤ) :
    ‖∑ x : (ZMod c)ˣ,
        ZMod.stdAddChar ((m : ZMod c) * (x : ZMod c) + (n : ZMod c) * (x : ZMod c)⁻¹)‖ ≤
      (3 : ℝ) ^ ((c.primeFactors.card : ℝ) / 4) *
        ((∏ p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p),
            p ^ c.factorization p : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        (c : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) c : ℝ) ^ (1 / 4 : ℝ) :=
  P2mLib.M17.m17_B4_kloosterman_bound c m n
