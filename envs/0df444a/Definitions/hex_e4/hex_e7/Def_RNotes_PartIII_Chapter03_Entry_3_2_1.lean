-- Prove2me | Definitions.hex_e4.hex_e7.Def_RNotes_PartIII_Chapter03_Entry_3_2_1
-- name    : RNotes_PartIII_Chapter03_Entry_3_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:51:18.026479+00:00
-- url     : https://prove2.me/theorems/e4e7d56c-1b6c-5e21-93e2-e0e99bbf92e5
-- title:
--   Lost Notebook formalization support module PartIII.Chapter03.Entry_3_2_1
-- statement:
--   Support module `RNotes.PartIII.Chapter03.Entry_3_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter03.Entry_3_2_1 of the rnote repository at 10f18208.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part III, Chapter 3, Entry 3.2.1

Ramanujan's bilateral Lambert-series identity, equation (3.2.1).

The printed source writes

  (q;q)_∞^2 / ((qa;q)_∞ (q/a;q)_∞)
    = sum_{k in Z} (-1)^k q^{k(k+1)/2} (1-a) / (1-a q^k).

We expose both this source-faithful form and the normalized form obtained by
dividing by `1-a`:

  sum_{k in Z} (-1)^k q^{k(k+1)/2} / (1-a q^k)
    = (q;q)_∞^2 /
        ((1-a) (qa;q)_∞ (q/a;q)_∞).

The connection to Jacobi's triple product is recorded by identifying

  (a;q)_∞ (q/a;q)_∞ (q;q)_∞

with the direct Ramanujan theta value `f(-a,-q/a)`.  The head-factor identity
`(a;q)_∞ = (1-a)(aq;q)_∞` then turns the denominator in the normalized
Lambert product into a Jacobi triple-product denominator.
-/

namespace RNotes.PartIII.Chapter03.Entry_3_2_1

open RNotes
open scoped BigOperators

noncomputable section

/-! ## Integer triangular exponent -/

/-- The nonnegative integer `k(k+1)/2` occurring in the numerator. -/
abbrev triangularExponent (k : ℤ) : ℕ :=
  RNotes.thetaForwardExponent k

/-- `triangularExponent` really is `k(k+1)/2`, viewed in `ℤ`. -/
theorem triangularExponent_cast (k : ℤ) :
    ((triangularExponent k : ℕ) : ℤ) = k * (k + 1) / 2 := by
  simpa [triangularExponent, RNotes.thetaForwardInteger] using
    (RNotes.thetaForwardExponent_cast k)

/-! ## Bilateral Lambert series -/

/-- Ramanujan's `rho_k = (-1)^k q^{k(k+1)/2}`. -/
def rho (q : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * q ^ triangularExponent k

/-- The unweighted bilateral Lambert summand requested in the normalized
form of Entry 3.2.1. -/
def lambertTerm (z q : ℂ) (k : ℤ) : ℂ :=
  rho q k / (1 - z * q ^ k)

/-- The bilateral sum is genuinely indexed by all integers. -/
noncomputable def bilateralLambert (z q : ℂ) : ℂ :=
  ∑' k : ℤ, lambertTerm z q k

/-- The source-faithful summand, including Ramanujan's factor `1-z`. -/
def sourceTerm (z q : ℂ) (k : ℤ) : ℂ :=
  rho q k * (1 - z) / (1 - z * q ^ k)

/-- The right side exactly as printed in Entry 3.2.1. -/
noncomputable def sourceSeries (z q : ℂ) : ℂ :=
  ∑' k : ℤ, sourceTerm z q k

/-! ## Analytic domain -/

/-- The regular locus for the bilateral formula.

`q != 0` is included because negative integer powers occur in `q^k`.
`z != 0` is needed for `(q/z;q)_∞` and the Jacobi-product bridge.
`poleFree` excludes every pole `z q^k = 1` of the bilateral summand.
-/
structure RegularDomain (z q : ℂ) : Prop where
  qNorm : ‖q‖ < 1
  qNeZero : q ≠ 0
  zNeZero : z ≠ 0
  poleFree : ∀ k : ℤ, 1 - z * q ^ k ≠ 0

/-- The full analytic domain used by the statement file.

The raw `tsum` is Lean-total, so we explicitly record the summability evidence
rather than silently treating a non-summable `tsum` as an analytic series.
-/
def SourceDomain (z q : ℂ) : Prop :=
  RegularDomain z q ∧ Summable (lambertTerm z q)

/-- The pole condition at `k=0` excludes `z=1`, so the normalization by
`1-z` is legitimate. -/
theorem one_sub_z_ne_zero
    {z q : ℂ} (h : RegularDomain z q) :
    1 - z ≠ 0 := by
  have h0 := h.poleFree (0 : ℤ)
  simpa using h0

/-- The product factors occurring in Entry 3.2.1 all converge on `|q|<1`. -/
theorem productFactors_converge
    {z q : ℂ} (h : RegularDomain z q) :
    RNotes.QPochhammerConverges (q * z) q ∧
      RNotes.QPochhammerConverges (q / z) q ∧
      RNotes.QPochhammerConverges q q := by
  exact ⟨RNotes.qPochhammer_converges (q * z) q h.qNorm,
    RNotes.qPochhammer_converges (q / z) q h.qNorm,
    RNotes.qPochhammer_converges q q h.qNorm⟩

/-! ## Product sides -/

/-- The product side exactly as printed in Entry 3.2.1. -/
noncomputable def sourceProduct (z q : ℂ) : ℂ :=
  RNotes.eulerFunction q ^ 2 /
    (RNotes.qPochhammerInfinity (q * z) q *
      RNotes.qPochhammerInfinity (q / z) q)

/-- Product side of the normalized identity requested in the prompt. -/
noncomputable def normalizedProduct (z q : ℂ) : ℂ :=
  RNotes.eulerFunction q ^ 2 /
    ((1 - z) *
      RNotes.qPochhammerInfinity (q * z) q *
      RNotes.qPochhammerInfinity (q / z) q)

/-- Entry 3.2.1 exactly as printed. -/
def literalStatement
    (z q : ℂ) (_h : SourceDomain z q) : Prop :=
  sourceProduct z q = sourceSeries z q

/-- Equivalent normalized form with the bare bilateral Lambert sum on the
left, matching the formula requested in the prompt. -/
def normalizedStatement
    (z q : ℂ) (_h : SourceDomain z q) : Prop :=
  bilateralLambert z q = normalizedProduct z q

/-! ## Relationship between printed and normalized series -/

/-- Pulling the constant factor `1-z` through the absolutely convergent
bilateral sum recovers the source series. -/
theorem sourceSeries_eq_one_sub_mul_bilateralLambert
    (z q : ℂ) (hs : Summable (lambertTerm z q)) :
    sourceSeries z q = (1 - z) * bilateralLambert z q := by
  rw [sourceSeries, bilateralLambert, ← hs.tsum_mul_left]
  apply tsum_congr
  intro k
  unfold sourceTerm lambertTerm
  ring

/-! ## Jacobi triple-product bridge -/

/-- The standard Jacobi denominator attached to `z` and base `q`. -/
noncomputable def jacobiDenominator (z q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity z q *
    RNotes.qPochhammerInfinity (q / z) q *
    RNotes.eulerFunction q

/-- Expose the first q-Pochhammer factor:
`(z;q)_∞ = (1-z)(zq;q)_∞`. -/
theorem qPochhammerInfinity_head_shift
    (z q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity z q =
      (1 - z) * RNotes.qPochhammerInfinity (q * z) q := by
  have h :=
    RNotes.qPochhammerInfinity_eq_finite_mul_shift z q hq 1
  simpa [RNotes.finiteQPoch_eq_prod_range, mul_comm] using h

/-- Direct Jacobi triple product in Ramanujan's two-parameter notation:

`f(-z,-q/z) = (z;q)_∞ (q/z;q)_∞ (q;q)_∞`.

The theorem `ramanujanTheta_eq_thetaProduct` is the repository's audited
bridge to the upstream Jacobi triple product.
-/
theorem thetaF_eq_jacobiDenominator
    (z q : ℂ) (h : RegularDomain z q) :
    RNotes.ramanujanTheta (-z) (-(q / z)) =
      jacobiDenominator z q := by
  have hab : (-z) * (-(q / z)) = q := by
    calc
      (-z) * (-(q / z)) = z * (q / z) := by ring
      _ = q := by field_simp [h.zNeZero]
  have hsecond : -(q / z) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero h.qNeZero h.zNeZero)
  have hnorm : ‖(-z) * (-(q / z))‖ < 1 := by
    rw [hab]
    exact h.qNorm
  calc
    RNotes.ramanujanTheta (-z) (-(q / z)) =
        RNotes.ramanujanThetaProduct (-z) (-(q / z)) :=
      RNotes.ramanujanTheta_eq_thetaProduct
        (-z) (-(q / z))
        (neg_ne_zero.mpr h.zNeZero) hsecond hnorm
    _ = jacobiDenominator z q := by
      simp [RNotes.ramanujanThetaProduct, jacobiDenominator,
        RNotes.eulerFunction, hab]

/-- After exposing the head factor `(1-z)`, the exact denominator of the
normalized Lambert product is the Jacobi triple-product denominator divided
by the Euler factor.  This is the clean structural connection between Entry
3.2.1 and Jacobi's triple product. -/
theorem thetaF_eq_normalizedDenominator_mul_euler
    (z q : ℂ) (h : RegularDomain z q) :
    RNotes.ramanujanTheta (-z) (-(q / z)) =
      ((1 - z) *
          RNotes.qPochhammerInfinity (q * z) q *
          RNotes.qPochhammerInfinity (q / z) q) *
        RNotes.eulerFunction q := by
  rw [thetaF_eq_jacobiDenominator z q h]
  unfold jacobiDenominator
  rw [qPochhammerInfinity_head_shift z q h.qNorm]

end

/-! ## Proof of Entry 3.2.1 (master, 2026-09-25)

On the annulus `|q| < |z| < 1/|q|` the identity is Part III Entry 4.2.2
(`entry_4_2_2`, proved).  Both sides of the normalized form satisfy
`F(zq) = -z F(z)` (`lambert_shift`, `product_shift`), which carries the
identity to every `z` in `RegularDomain` by induction over the annuli
`|q|^(n+1) < |z| < |q|^(-(n+1))`. -/

noncomputable section

theorem rho_eq_zpow (q : ℂ) (k : ℤ) :
    rho q k = (-1 : ℂ) ^ k * q ^ (k * (k + 1) / 2) := by
  unfold rho
  rw [← triangularExponent_cast k, zpow_natCast]

theorem summable_lambertTerm (z q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0) :
    Summable (lambertTerm z q) := by
  have hq1 : ‖q‖ < 1 := hq
  have hgeo : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hq
  have hpow0 : Filter.Tendsto (fun n : ℕ => ‖q‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · -- nonnegative indices: ‖term‖ ≤ 2 ‖q‖^n eventually
    apply Summable.of_norm_bounded_eventually (hgeo.mul_left 2)
    rw [Nat.cofinite_eq_atTop]
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖z‖ * ‖q‖ ^ n ≤ 1 / 2 := by
      have := (hpow0.const_mul ‖z‖)
      rw [mul_zero] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [hev] with n hn
    unfold lambertTerm rho
    have hden : 1 / 2 ≤ ‖1 - z * q ^ ((n : ℤ))‖ := by
      rw [zpow_natCast]
      have h1 : ‖z * q ^ n‖ ≤ 1 / 2 := by rw [norm_mul, norm_pow]; exact hn
      have := norm_sub_norm_le (1 : ℂ) (z * q ^ n)
      rw [norm_one] at this
      linarith
    have hT : n ≤ triangularExponent (n : ℤ) := by
      simp only [triangularExponent, thetaForwardExponent_natCast]
      rcases n with _ | m
      · simp
      · apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
        nlinarith
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    have hqT : ‖q‖ ^ triangularExponent (n : ℤ) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hq.le hT
    have hdpos : 0 < ‖1 - z * q ^ ((n : ℤ))‖ := by linarith
    rw [div_le_iff₀ hdpos]
    nlinarith [pow_nonneg (norm_nonneg q) n]
  · -- negative indices: ‖term‖ ≤ (2/‖z‖) ‖q‖^n eventually
    apply Summable.of_norm_bounded_eventually (hgeo.mul_left (2 / ‖z‖))
    rw [Nat.cofinite_eq_atTop]
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖q‖ ^ n ≤ ‖z‖ / 2 :=
      hpow0.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hev] with n hn
    unfold lambertTerm rho
    have hqn : 0 < ‖q‖ ^ n := pow_pos (norm_pos_iff.mpr hq0) n
    have hden : ‖z‖ / (2 * ‖q‖ ^ n) ≤ ‖1 - z * q ^ (-(n : ℤ))‖ := by
      rw [zpow_neg, zpow_natCast]
      have h1 : ‖z * (q ^ n)⁻¹‖ = ‖z‖ / ‖q‖ ^ n := by
        rw [norm_mul, norm_inv, norm_pow, div_eq_mul_inv]
      have h2 : 2 ≤ ‖z‖ / ‖q‖ ^ n := by rw [le_div_iff₀ hqn]; linarith
      have := norm_sub_norm_le (z * (q ^ n)⁻¹) (1 : ℂ)
      rw [norm_one, h1, norm_sub_rev] at this
      have h3 : ‖z‖ / (2 * ‖q‖ ^ n) = (‖z‖ / ‖q‖ ^ n) / 2 := by field_simp
      rw [h3]; linarith
    have hdpos : 0 < ‖z‖ / (2 * ‖q‖ ^ n) := by positivity
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    have hqT : ‖q‖ ^ triangularExponent (-(n : ℤ)) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hq.le
    rw [div_le_iff₀ (lt_of_lt_of_le hdpos hden)]
    calc ‖q‖ ^ triangularExponent (-(n : ℤ)) ≤ 1 := hqT
      _ = 2 / ‖z‖ * ‖q‖ ^ n * (‖z‖ / (2 * ‖q‖ ^ n)) := by field_simp
      _ ≤ 2 / ‖z‖ * ‖q‖ ^ n * ‖1 - z * q ^ (-(n : ℤ))‖ := by gcongr


theorem neg_one_zpow_one_sub (k : ℤ) : (-1 : ℂ) ^ (1 - k) = -(-1 : ℂ) ^ k := by
  rcases Int.even_or_odd k with hk | hk
  · have h1 : Odd (1 - k) := by rcases hk with ⟨m, hm⟩; exact ⟨-m, by omega⟩
    rw [hk.neg_one_zpow, h1.neg_one_zpow]
  · have h1 : Even (1 - k) := by rcases hk with ⟨m, hm⟩; exact ⟨-m, by omega⟩
    rw [hk.neg_one_zpow, h1.neg_one_zpow]; norm_num

theorem tri_sub_one (k : ℤ) : (k - 1) * k / 2 = k * (k + 1) / 2 + -k := by
  have h : k * (k + 1) = (k - 1) * k + k * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by norm_num)]
  ring

/-- The auxiliary theta sum `Σ (-1)^k q^{(k-1)k/2}` vanishes (pairing `k ↔ 1-k`). -/
theorem tsum_aux_theta_zero (q : ℂ) :
    ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ ((k - 1) * k / 2) = 0 := by
  set x : ℤ → ℂ := fun k => (-1 : ℂ) ^ k * q ^ ((k - 1) * k / 2) with hx
  have hsym : ∀ k, x (1 - k) = -x k := by
    intro k
    simp only [hx]
    rw [neg_one_zpow_one_sub, show (1 - k - 1) * (1 - k) = (k - 1) * k by ring]
    ring
  have h := (Equiv.subLeft (1 : ℤ)).tsum_eq x
  simp only [Equiv.subLeft_apply] at h
  rw [show (fun k => x (1 - k)) = fun k => -x k from funext hsym, tsum_neg] at h
  change ∑' k, x k = 0
  linear_combination -h / 2

theorem lambertTerm_shift_term (z q : ℂ) (hq0 : q ≠ 0)
    (hpole : ∀ k : ℤ, 1 - z * q ^ k ≠ 0) (k : ℤ) :
    lambertTerm (z * q) q (k - 1) =
      -z * lambertTerm z q k - (-1 : ℂ) ^ k * q ^ ((k - 1) * k / 2) := by
  have hp := hpole k
  have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
  have hp' : 1 - q ^ k * z ≠ 0 := by rw [mul_comm]; exact hp
  have hden : 1 - z * q * q ^ (k - 1) = 1 - z * q ^ k := by
    rw [zpow_sub₀ hq0, zpow_one]; field_simp
  have hsgn : (-1 : ℂ) ^ (k - 1) = -(-1 : ℂ) ^ k := by
    rw [zpow_sub₀ (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0), zpow_one, div_neg, div_one]
  have hexp : q ^ ((k - 1) * (k - 1 + 1) / 2) = q ^ (k * (k + 1) / 2) * (q ^ k)⁻¹ := by
    rw [show k - 1 + 1 = k by ring, tri_sub_one, zpow_add₀ hq0, zpow_neg]
  have hexp2 : q ^ ((k - 1) * k / 2) = q ^ (k * (k + 1) / 2) * (q ^ k)⁻¹ := by
    rw [tri_sub_one, zpow_add₀ hq0, zpow_neg]
  unfold lambertTerm
  rw [rho_eq_zpow, rho_eq_zpow, hden, hsgn, hexp, hexp2]
  generalize q ^ (k * (k + 1) / 2) = T
  generalize (-1 : ℂ) ^ k = s
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem lambert_shift (z q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hpole : ∀ k : ℤ, 1 - z * q ^ k ≠ 0) :
    bilateralLambert (z * q) q = -z * bilateralLambert z q := by
  have hs1 := summable_lambertTerm z q hq hq0 hz0
  have hs2 := summable_lambertTerm (z * q) q hq hq0 (mul_ne_zero hz0 hq0)
  have hs2' : Summable fun k : ℤ => lambertTerm (z * q) q (k - 1) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs2
  have hre : bilateralLambert (z * q) q = ∑' k : ℤ, lambertTerm (z * q) q (k - 1) :=
    ((Equiv.subRight (1 : ℤ)).tsum_eq (lambertTerm (z * q) q)).symm
  have hterm := lambertTerm_shift_term z q hq0 hpole
  have hx : Summable fun k : ℤ => (-1 : ℂ) ^ k * q ^ ((k - 1) * k / 2) := by
    have hfun : (fun k : ℤ => (-1 : ℂ) ^ k * q ^ ((k - 1) * k / 2)) =
        fun k => -z * lambertTerm z q k - lambertTerm (z * q) q (k - 1) :=
      funext fun k => by rw [hterm k]; ring
    rw [hfun]
    have h3 := (hs1.mul_left (-z)).sub hs2'
    try simp only [Pi.sub_def] at h3
    exact h3
  rw [hre, tsum_congr hterm, (hs1.mul_left (-z)).tsum_sub hx, tsum_mul_left,
    tsum_aux_theta_zero, sub_zero]
  rfl


theorem poch_qz_ne_zero (z q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hpole : ∀ k : ℤ, 1 - z * q ^ k ≠ 0) :
    RNotes.qPochhammerInfinity (q * z) q ≠ 0 := by
  apply RNotes.qPochhammerInfinity_ne_zero _ _ hq
  intro n
  have h := hpole ((n + 1 : ℕ) : ℤ)
  rw [zpow_natCast] at h
  unfold qPochhammerFactor
  rw [show q * z * q ^ n = z * q ^ (n + 1) by ring]
  exact h

theorem poch_qdivz_ne_zero (z q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hpole : ∀ k : ℤ, 1 - z * q ^ k ≠ 0) :
    RNotes.qPochhammerInfinity (q / z) q ≠ 0 := by
  apply RNotes.qPochhammerInfinity_ne_zero _ _ hq
  intro n
  have h := hpole (-((n + 1 : ℕ) : ℤ))
  rw [zpow_neg, zpow_natCast] at h
  unfold qPochhammerFactor
  intro h0
  apply h
  have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq0
  have : q ^ (n + 1) = z := by
    field_simp at h0
    linear_combination -h0 + q ^ (n + 1) * 0
  rw [this]; field_simp; ring

theorem product_shift (z q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hpole : ∀ k : ℤ, 1 - z * q ^ k ≠ 0) :
    normalizedProduct (z * q) q = -z * normalizedProduct z q := by
  have hA := poch_qz_ne_zero z q hq hq0 hpole
  have hB := poch_qdivz_ne_zero z q hq hq0 hz0 hpole
  have h1 : 1 - z ≠ 0 := by simpa using hpole 0
  have h2 : 1 - z * q ≠ 0 := by simpa using hpole 1
  have hsA := qPochhammerInfinity_head_shift (q * z) q hq
  have hsB := qPochhammerInfinity_head_shift (1 / z) q hq
  rw [show q * (1 / z) = q / z by ring] at hsB
  unfold normalizedProduct
  rw [show q * (z * q) = q * (q * z) by ring, show q / (z * q) = 1 / z by field_simp, hsB]
  rw [hsA] at hA
  have hA' : RNotes.qPochhammerInfinity (q * (q * z)) q ≠ 0 := right_ne_zero_of_mul hA
  have h3 : 1 - 1 / z ≠ 0 := by
    intro h; apply h1; field_simp at h; linear_combination -h
  have h2' : 1 - q * z ≠ 0 := by rw [mul_comm]; exact h2
  rw [hsA]
  have hz1 : z - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
  generalize RNotes.qPochhammerInfinity (q * (q * z)) q = C at hA' ⊢
  generalize RNotes.qPochhammerInfinity (q / z) q = D at hB ⊢
  field_simp
  ring


theorem annulus_case (w q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hwq : ‖w * q‖ < 1) (hqw : ‖q / w‖ < 1) :
    bilateralLambert w q = normalizedProduct w q := by
  have h := RNotes.PartIII.Chapter04.Entry_4_2_2.entry_4_2_2 w q hw0 hw1 hq hq0 hwq hqw
  have hL : RNotes.PartIII.Chapter04.Entry_4_2_1.entry421LHS w q = sourceProduct w q := by
    unfold RNotes.PartIII.Chapter04.Entry_4_2_1.entry421LHS sourceProduct
      RNotes.eulerFunction
    rw [mul_comm w q]
    rfl
  have hR : RNotes.PartIII.Chapter04.Entry_4_2_2.entry422RHS w q =
      (1 - w) * bilateralLambert w q := by
    unfold RNotes.PartIII.Chapter04.Entry_4_2_2.entry422RHS bilateralLambert
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold lambertTerm RNotes.PartIII.Chapter04.Entry_4_2_2.rho
    rw [rho_eq_zpow]
    ring
  rw [hL, hR] at h
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hN : bilateralLambert w q = sourceProduct w q / (1 - w) := by
    rw [h]; field_simp
  rw [hN]
  unfold sourceProduct normalizedProduct
  rw [div_div, mul_comm _ (1 - w), mul_assoc]

theorem regular_mul_q {w q : ℂ} (h : RegularDomain w q) : RegularDomain (w * q) q :=
  ⟨h.qNorm, h.qNeZero, mul_ne_zero h.zNeZero h.qNeZero, fun k => by
    rw [mul_assoc, ← zpow_one_add₀ h.qNeZero]; exact h.poleFree (1 + k)⟩

theorem regular_div_q {w q : ℂ} (h : RegularDomain w q) : RegularDomain (w / q) q :=
  ⟨h.qNorm, h.qNeZero, div_ne_zero h.zNeZero h.qNeZero, fun k => by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_mul_inv, ← zpow_sub_one₀ h.qNeZero]
    exact h.poleFree (k - 1)⟩

theorem shift_F {w q : ℂ} (h : RegularDomain w q) :
    bilateralLambert (w * q) q - normalizedProduct (w * q) q =
      -w * (bilateralLambert w q - normalizedProduct w q) := by
  rw [lambert_shift w q h.qNorm h.qNeZero h.zNeZero h.poleFree,
    product_shift w q h.qNorm h.qNeZero h.zNeZero h.poleFree]
  ring

theorem normalized_of_regular (z q : ℂ) (h : RegularDomain z q) :
    bilateralLambert z q = normalizedProduct z q := by
  set r := ‖q‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr h.qNeZero
  have hr1 : r < 1 := h.qNorm
  have key : ∀ n : ℕ, ∀ w : ℂ, RegularDomain w q → r ^ (n + 1) < ‖w‖ →
      ‖w‖ * r ^ (n + 1) < 1 → bilateralLambert w q = normalizedProduct w q := by
    intro n
    induction n with
    | zero =>
      intro w hw h1 h2
      simp only [zero_add, pow_one] at h1 h2
      have hw1 : w ≠ 1 := by
        have := hw.poleFree 0; intro h; apply this; rw [h]; simp
      apply annulus_case w q hw.qNorm hw.qNeZero hw.zNeZero hw1
      · rw [norm_mul]; exact h2
      · rw [norm_div, div_lt_one (norm_pos_iff.mpr hw.zNeZero)]; exact h1
    | succ n ih =>
      intro w hw h1 h2
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw.zNeZero
      have hrn : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
      by_cases hA : ‖w‖ ≤ r ^ (n + 1)
      · -- shift up: w = (w/q) * q
        have hv := regular_div_q hw
        have hnv : ‖w / q‖ = ‖w‖ / r := by rw [norm_div]
        have hv1 : r ^ (n + 1) < ‖w / q‖ := by
          rw [hnv, lt_div_iff₀ hr0, ← pow_succ]; exact h1
        have hv2 : ‖w / q‖ * r ^ (n + 1) < 1 := by
          rw [hnv, div_mul_eq_mul_div, div_lt_one hr0, pow_succ]
          calc ‖w‖ * (r ^ n * r) ≤ r ^ (n + 1) * (r ^ n * r) := by gcongr
            _ = r ^ (2 * n + 1) * r := by ring
            _ < 1 * r := by
                gcongr; exact pow_lt_one₀ hr0.le hr1 (by omega)
            _ = r := one_mul r
        have hFv := ih (w / q) hv hv1 hv2
        have hs := shift_F hv
        rw [div_mul_cancel₀ w hw.qNeZero, hFv, sub_self, mul_zero] at hs
        exact sub_eq_zero.mp hs
      · by_cases hB : 1 ≤ ‖w‖ * r ^ (n + 1)
        · have hv := regular_mul_q hw
          have hnv : ‖w * q‖ = ‖w‖ * r := by rw [norm_mul]
          have hv1 : r ^ (n + 1) < ‖w * q‖ := by
            rw [hnv]
            have : r ^ (n + 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
            have h3 : 1 ≤ ‖w‖ * r := by
              calc 1 ≤ ‖w‖ * r ^ (n + 1) := hB
                _ ≤ ‖w‖ * r := by
                  gcongr; exact pow_le_of_le_one hr0.le hr1.le (by omega)
            linarith
          have hv2 : ‖w * q‖ * r ^ (n + 1) < 1 := by
            rw [hnv, mul_assoc, ← pow_succ']; exact h2
          have hFv := ih (w * q) hv hv1 hv2
          have hs := shift_F hw
          rw [hFv, sub_self] at hs
          have : bilateralLambert w q - normalizedProduct w q = 0 := by
            have hw0 : -w ≠ 0 := neg_ne_zero.mpr hw.zNeZero
            exact (mul_eq_zero.mp hs.symm).resolve_left hw0
          exact sub_eq_zero.mp this
        · push_neg at hA hB
          exact ih w hw hA hB
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr h.zNeZero
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hzpos (inv_pos.mpr hzpos)) hr1
  have hn1 : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  apply key n z h
  · exact lt_of_le_of_lt hn1 (lt_of_lt_of_le hn (min_le_left _ _))
  · have : r ^ (n + 1) < ‖z‖⁻¹ := lt_of_le_of_lt hn1 (lt_of_lt_of_le hn (min_le_right _ _))
    calc ‖z‖ * r ^ (n + 1) < ‖z‖ * ‖z‖⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hzpos.ne'

end

/-! ## The entry

Added by the master, 2026-09-24: this file stated Entry 3.2.1 only as the
`Prop` `literalStatement`, with no theorem, so the obligation was invisible to
the sorry count.  Master check (Python, 400-factor products, |k| < 80): the
printed identity holds to ≤ 2e-15 at `(q, a) = (0.3, 0.7), (0.5, 1.3+0.2i),
(0.2+0.3i, −0.9)`.  TRUE. -/

/-- **Entry 3.2.1**, (3.2.1). -/
theorem entry_3_2_1 (z q : ℂ) (h : SourceDomain z q) : literalStatement z q h := by
  unfold literalStatement
  rw [sourceSeries_eq_one_sub_mul_bilateralLambert z q h.2, normalized_of_regular z q h.1]
  have h1 := one_sub_z_ne_zero h.1
  unfold sourceProduct normalizedProduct
  field_simp


end RNotes.PartIII.Chapter03.Entry_3_2_1


