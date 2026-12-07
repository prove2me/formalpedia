-- Prove2me | Definitions.hex_fb.hex_07.Def_RNotes_PartI_Chapter03_Entry_3_2_5
-- name    : RNotes_PartI_Chapter03_Entry_3_2_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:56:51.664528+00:00
-- url     : https://prove2.me/theorems/fb070cb0-2d2f-5e50-8497-87d0a9e4045e
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_5
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_5 of the rnote repository at 10f18208.

import Definitions.hex_c2.hex_59.Def_RNotes_PartI_Chapter03_Basic
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_d8.hex_23.Def_RNotes_PartI_Chapter03_CharacterLambertFive
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.5

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 87
(one-based PDF page 97); lost notebook p. 363.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.05-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.5 (p. 363). If
        v := R(q⁵),                                              (3.2.2)
    then
        q (v + 1/v) f⁵(−q⁵)/f(−q) = 1 + ∑_{n=1}^∞ ( n qⁿ/(1 − qⁿ) − 25 n q^{25n}/(1 − q^{25n}) ).

Here `R(q⁵) = (q⁵)^{1/5} F(q⁵) = q F(q⁵)` by (3.1.1)--(3.1.2), taking the
fifth root `q` of `q⁵` (the root for which `R(q⁵)` is the analytic function
`q/(1 + q⁵/(1 + q¹⁰/(1 + ⋯)))`, as in the book's own Entry 3.2.14).

Numerical check (mpmath, 40 digits, cf depth 400, 300-term Lambert sums):
residuals 1.6e-40, 3.2e-40, 1.4e-40 at `q = 0.3, 0.2+0.35i, −0.5+0.1i`.
Verdict: TRUE.

Formalisation: the left side is evaluated at the continued-fraction
approximants `v_n = q · Fapprox(q⁵) n` and asserted to converge to the right
side; no hypothesis beyond `0 < |q| < 1` (`q ≠ 0` because `1/v` is undefined
at `q = 0`).

Proof strategy (Q17629, Q17648):
1. Fapprox_tendsto_U: Fapprox(z) → U(z) where U is the product formula
2. vApprox_tendsto_productV: vApprox(q) → productV(q) = q * U(q⁵)
3. entry_3_2_5_of_scalar: conditional proof given productV_lambert
4. productV_lambert: uses reciprocal_identity and character_lambert_five (Q17637)
-/

namespace RNotes.PartI.Chapter03.Entry_3_2_5

open Filter
open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotes.PartI.Chapter02.ProductDerivative
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U U_ne_zero norm_power_lt_one reciprocal_identity)
open scoped Topology BigOperators


/-- The `n`-th approximant of `v = R(q⁵) = q F(q⁵)`. -/
noncomputable def vApprox (q : ℂ) (n : ℕ) : ℂ :=
  q * Fapprox (q ^ 5) n

/-- Right side of Entry 3.2.5. -/
noncomputable def rhs (q : ℂ) : ℂ :=
  1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) -
    25 * ((n + 1 : ℕ) : ℂ) * q ^ (25 * (n + 1)) / (1 - q ^ (25 * (n + 1))))

/-- The product formula for v. -/
private noncomputable def productV (q : ℂ) : ℂ :=
  q * RNotes.PartI.Chapter01.Entry_1_3_1_Products.U (q ^ 5)

/-- Existing Schur convergence, converted to the Chapter 1 U product. -/
private theorem Fapprox_tendsto_U (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (Fapprox z) atTop
      (nhds (RNotes.PartI.Chapter01.Entry_1_3_1_Products.U z)) := by
  have ht := Fapprox_tendsto_H_div_G z hz
  have he : H z / G z =
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.U z := by
    calc
      H z / G z = RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC z :=
        RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC z hz
      _ = RNotes.PartI.Chapter01.Entry_1_3_1_Products.U z := by
        simp only [RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC,
          RNotes.PartI.Chapter01.Entry_1_3_1_Products.U,
          RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct,
          RNotes.PartI.Chapter03.poch, pow_one]
  simpa only [he] using ht

private theorem productV_ne_zero (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : productV q ≠ 0 := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  exact mul_ne_zero hq0
    (RNotes.PartI.Chapter01.Entry_1_3_1_Products.U_ne_zero
      (q ^ 5) h5)

/-- Convergence of vApprox to productV. -/
private theorem vApprox_tendsto_productV (q : ℂ)
    (hq : ‖q‖ < 1) :
    Tendsto (vApprox q) atTop (nhds (productV q)) := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have ht :=
    (tendsto_const_nhds (x := q)).mul
      (Fapprox_tendsto_U (q ^ 5) h5)
  first | (have hsimpa_aux := ht; simp only [vApprox, productV] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp only [vApprox, productV] at hsimpa_aux ⊢; exact hsimpa_aux) | exact ht | (delta vApprox; simpa only [vApprox, productV] using ht) | (delta productV; simpa only [vApprox, productV] using ht) | simpa only [vApprox, productV] using ht

/-- The weighted Lambert series with character chi5. -/
private noncomputable def weightedLambert5 (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    (((RNotesQseries.Pending.Ch15RODE.legendre5 (n+1) : ℤ) : ℂ) *
      ((n+1 : ℕ) : ℂ) * z^(n+1) / (1-z^(n+1)))

private def entry325Chi5 (m : ℕ) : ℂ :=
  ((RNotesQseries.Pending.Ch15RODE.legendre5 m : ℤ) : ℂ)

private lemma entry325Chi5_norm_le (m : ℕ) : ‖entry325Chi5 m‖ ≤ 1 := by
  have hm : m % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : m % 5 <;>
    norm_num [entry325Chi5, RNotesQseries.Pending.Ch15RODE.legendre5, h]

private lemma entry325Chi5_period (a n : ℕ) :
    entry325Chi5 (a + 5*n) = entry325Chi5 a := by
  have h : (a + 5*n) % 5 = a % 5 := by omega
  simp only [entry325Chi5, RNotesQseries.Pending.Ch15RODE.legendre5, h]

private def entry325ModFiveEquiv : (Fin 5 × ℕ) ≃ ℕ where
  toFun p := p.1.val + 5*p.2
  invFun n := (⟨n%5, Nat.mod_lt _ (by decide)⟩, n/5)
  left_inv := by
    rintro ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (i.val+5*n)%5 = i.val
      omega
    · change (i.val+5*n)/5 = n
      omega
  right_inv := by
    intro n
    change n%5+5*(n/5) = n
    omega

private lemma entry325_tsum_modFive (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ, f n) =
      ∑ i : Fin 5, ∑' j : ℕ, f (i.val+5*j) := by
  have hs : Summable (fun p : Fin 5 × ℕ => f (p.1.val+5*p.2)) :=
    entry325ModFiveEquiv.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin 5 × ℕ, f (p.1.val+5*p.2) :=
      (entry325ModFiveEquiv.tsum_eq f).symm
    _ = _ := by rw [hs.tsum_prod, tsum_fintype]

private lemma entry325_weightedLambert5_summable (z : ℂ)
    (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ =>
      entry325Chi5 (n+1) * weightedLambertTerm 1 1 z n) := by
  have hs := weightedLambertTerm_summable 1 1 (by decide) (by decide) hz
  apply hs.norm.of_norm_bounded
  intro n
  rw [norm_mul]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (entry325Chi5_norm_le (n+1))
      (norm_nonneg (weightedLambertTerm 1 1 z n))

private lemma weightedLambert5_eq_weighted (z : ℂ) :
    weightedLambert5 z =
      ∑' n : ℕ, entry325Chi5 (n+1) * weightedLambertTerm 1 1 z n := by
  unfold weightedLambert5
  apply tsum_congr
  intro n
  simp only [entry325Chi5, weightedLambertTerm, one_mul, Nat.add_comm 1 n]
  ring

/-- Split the character-weighted Lambert series into its four nonzero
residue classes modulo five. -/
private theorem weightedLambert5_eq_moving (z : ℂ) (hz : ‖z‖ < 1) :
    weightedLambert5 z =
      z * (movingLambertSum 1 5 z + movingLambertSum 4 5 z -
        movingLambertSum 2 5 z - movingLambertSum 3 5 z) := by
  let f : ℕ → ℂ := fun n =>
    entry325Chi5 (n+1) * weightedLambertTerm 1 1 z n
  have hseries : weightedLambert5 z = ∑' n : ℕ, f n := by
    rw [weightedLambert5_eq_weighted]
  have hs : Summable f := by
    simpa [f] using entry325_weightedLambert5_summable z hz
  have hrow (i : Fin 5) :
      (∑' j : ℕ, f (i.val+5*j)) =
        entry325Chi5 (i.val+1) *
          (∑' j : ℕ, weightedLambertTerm (i.val+1) 5 z j) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    dsimp [f]
    rw [show i.val+5*j+1 = (i.val+1)+5*j by omega,
      entry325Chi5_period]
    simp only [weightedLambertTerm]
    rw [show 1+1*(i.val+5*j) = (i.val+1)+5*j by omega]
  calc
    weightedLambert5 z = ∑' n : ℕ, f n := hseries
    _ = ∑ i : Fin 5, ∑' j : ℕ, f (i.val+5*j) :=
      entry325_tsum_modFive f hs
    _ = z * (movingLambertSum 1 5 z + movingLambertSum 4 5 z -
        movingLambertSum 2 5 z - movingLambertSum 3 5 z) := by
      simp_rw [hrow]
      have hvalues :
          (∑ i : Fin 5, entry325Chi5 (i.val+1) *
            (∑' j : ℕ, weightedLambertTerm (i.val+1) 5 z j)) =
          (∑' j : ℕ, weightedLambertTerm 1 5 z j) -
            (∑' j : ℕ, weightedLambertTerm 2 5 z j) -
            (∑' j : ℕ, weightedLambertTerm 3 5 z j) +
            (∑' j : ℕ, weightedLambertTerm 4 5 z j) := by
        norm_num [Fin.sum_univ_succ, entry325Chi5,
          RNotesQseries.Pending.Ch15RODE.legendre5] <;> ring
      rw [hvalues,
        ← mul_movingLambertSum 1 5 (by decide) z,
        ← mul_movingLambertSum 2 5 (by decide) z,
        ← mul_movingLambertSum 3 5 (by decide) z,
        ← mul_movingLambertSum 4 5 (by decide) z]
      ring

/-- The character identity at level 5: 1 - 5*M(z) = E(z)^5/E(z^5). -/
private theorem analytic_chan11_7 (z : ℂ) (hz : ‖z‖ < 1) :
    (1 - 5 * weightedLambert5 z) * fm (z^5) = fm z ^ 5 := by
  have hmove := weightedLambert5_eq_moving z hz
  have hchar := RNotes.PartI.Chapter03.CharacterLambertFive.character_lambert_five z hz
  have hchar' : 5 * weightedLambert5 z =
      1 - fm z ^ 5 / fm (z ^ 5) := by
    calc
      5 * weightedLambert5 z =
          5 * (z * (movingLambertSum 1 5 z + movingLambertSum 4 5 z -
            movingLambertSum 2 5 z - movingLambertSum 3 5 z)) := by rw [hmove]
      _ = 5 * z * (movingLambertSum 1 5 z + movingLambertSum 4 5 z -
            movingLambertSum 2 5 z - movingLambertSum 3 5 z) := by ring
      _ = _ := hchar
  have hz5 : ‖z^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hn : fm (z^5) ≠ 0 := by
    simpa only [movingProduct, pow_one] using
      (movingProduct_ne_zero 1 1 (by decide) (by decide) hz5)
  have hmul : (5 * weightedLambert5 z) * fm (z^5) =
      fm (z^5) - fm z ^ 5 := by
    calc
      (5 * weightedLambert5 z) * fm (z^5) =
          (1 - fm z ^ 5 / fm (z^5)) * fm (z^5) := by rw [hchar']
      _ = fm (z^5) - fm z ^ 5 := by field_simp [hn]
  calc
    (1 - 5 * weightedLambert5 z) * fm (z^5) =
        fm (z^5) - (5 * weightedLambert5 z) * fm (z^5) := by ring
    _ = fm z ^ 5 := by rw [hmul]; ring

/-! ## Derivatives and the reciprocal product identity -/

/-- The derivative of the RR unit product, with the sign opposite to the
derivative of the reciprocal continued fraction. -/
private theorem U_hasDerivAt (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt U
      (-U z * (movingLambertSum 1 5 z + movingLambertSum 4 5 z -
        movingLambertSum 2 5 z - movingLambertSum 3 5 z)) z := by
  have h1 := hasDerivAt_residue_one hz
  have h2 := hasDerivAt_residue_two hz
  have h3 := hasDerivAt_residue_three hz
  have h4 := hasDerivAt_residue_four hz
  have hn2 := movingProduct_ne_zero 2 5 (by decide) (by decide) hz
  have hn3 := movingProduct_ne_zero 3 5 (by decide) (by decide) hz
  have h := (h1.mul h4).div (h2.mul h3) (mul_ne_zero hn2 hn3)
  change HasDerivAt
    (fun t : ℂ => (movingProduct 1 5 t * movingProduct 4 5 t) /
      (movingProduct 2 5 t * movingProduct 3 5 t))
    (-((movingProduct 1 5 z * movingProduct 4 5 z) /
      (movingProduct 2 5 z * movingProduct 3 5 z)) *
      (movingLambertSum 1 5 z + movingLambertSum 4 5 z -
        movingLambertSum 2 5 z - movingLambertSum 3 5 z)) z
  have halg (p1 p2 p3 p4 l1 l2 l3 l4 : ℂ)
      (hp2 : p2 ≠ 0) (hp3 : p3 ≠ 0) :
      (((-p1*l1)*p4 + p1*(-p4*l4))*(p2*p3) -
        (p1*p4)*((-p2*l2)*p3 + p2*(-p3*l3))) / (p2*p3)^2 =
      -((p1*p4)/(p2*p3))*(l1+l4-l2-l3) := by
    field_simp [hp2, hp3] <;> ring
  apply h.congr_deriv
  exact halg (movingProduct 1 5 z) (movingProduct 2 5 z)
    (movingProduct 3 5 z) (movingProduct 4 5 z)
    (movingLambertSum 1 5 z) (movingLambertSum 2 5 z)
    (RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum 3 5 z)
    (RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum 4 5 z)
    (hp2 := hn2) (hp3 := hn3)

private theorem fm_hasDerivAt_scaled (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt fm (-fm z * lambert z / z) z := by
  have hd := (hasDerivAt_fm hz).differentiableAt.hasDerivAt
  have hmul := mul_deriv_fm hz
  have he : deriv fm z = -fm z * lambert z / z := by
    apply (eq_div_iff hz0).2
    rw [mul_comm (deriv fm z) z]
    exact hmul
  rw [he] at hd
  exact hd

private theorem rhs_eq_lambert (q : ℂ) (hq : ‖q‖ < 1) :
    rhs q = 1 + lambert q - 25 * lambert (q ^ 25) := by
  have h25 := norm_power_lt_one q hq 25 (by decide)
  have hs1 := weightedLambertTerm_summable 1 1 (by decide) (by decide) hq
  have hs2 := weightedLambertTerm_summable 1 1 (by decide) (by decide) h25
  have hterm : (∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) -
      25 * ((n + 1 : ℕ) : ℂ) * q ^ (25 * (n + 1)) /
        (1 - q ^ (25 * (n + 1))))) =
      ∑' n : ℕ, (weightedLambertTerm 1 1 q n -
        25 * weightedLambertTerm 1 1 (q ^ 25) n) := by
    apply tsum_congr
    intro n
    simp only [weightedLambertTerm, one_mul, Nat.add_comm 1 n, pow_mul]
    ring
  have hL (z : ℂ) : (∑' n : ℕ, weightedLambertTerm 1 1 z n) = lambert z := by
    unfold lambert
    apply tsum_congr
    intro n
    simp only [weightedLambertTerm, one_mul, Nat.add_comm 1 n]
  unfold rhs
  rw [hterm, hs1.tsum_sub (hs2.mul_left (25 : ℂ)), tsum_mul_left,
    hL q, hL (q ^ 25)] <;> ring

/-- The scalar identity: q*(productV + 1/productV)*fm(q⁵)⁵/fm(q) = rhs. -/
theorem productV_lambert (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * (productV q + 1 / productV q) * fm (q ^ 5) ^ 5 / fm q = rhs q := by
  let u : ℂ := U (q ^ 5)
  let a : ℂ := fm q
  let b : ℂ := fm (q ^ 25)
  let c : ℂ := fm (q ^ 5) ^ 5
  let L : ℂ := lambert q
  let M : ℂ := lambert (q ^ 25)
  let D : ℂ := movingLambertSum 1 5 (q ^ 5) + movingLambertSum 4 5 (q ^ 5) -
    movingLambertSum 2 5 (q ^ 5) - movingLambertSum 3 5 (q ^ 5)
  let s : ℂ := 1 / u - q - q ^ 2 * u
  let d : ℂ := u * (c / b - 1) / q
  have h5 := norm_power_lt_one q hq 5 (by decide)
  have h25 := norm_power_lt_one q hq 25 (by decide)
  have ha0 : a ≠ 0 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hb0 : b ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 25) (q ^ 25) h25 h25
  have hu0 : u ≠ 0 := U_ne_zero (q ^ 5) h5

  -- The residue-class Lambert identity supplies the logarithmic derivative
  -- of U(q⁵).  The factor 5 is the derivative of the moving base.
  have hchar : 5 * q ^ 5 * D = 1 - c / b := by
    simpa only [D, c, b, show (q ^ 5) ^ 5 = q ^ 25 by ring] using
      (RNotes.PartI.Chapter03.CharacterLambertFive.character_lambert_five (q ^ 5) h5)
  have hd0 : HasDerivAt (fun t : ℂ => U (t ^ 5))
      ((-u * D) * (5 * q ^ 4)) q := by
    have h := (U_hasDerivAt (q ^ 5) h5).comp q (hasDerivAt_pow 5 q)
    simpa [u, D, Function.comp_def] using h
  have hdeq : (-u * D) * (5 * q ^ 4) = d := by
    dsimp only [d]
    apply (eq_div_iff hq0).2
    calc
      (-u * D) * (5 * q ^ 4) * q = -u * (5 * q ^ 5 * D) := by ring
      _ = u * (c / b - 1) := by rw [hchar]; ring
  have hd : HasDerivAt (fun t : ℂ => U (t ^ 5)) d q := by
    rw [hdeq] at hd0
    exact hd0

  -- Euler logarithmic derivatives at q and the moving base q²⁵.
  have ha : HasDerivAt fm (-a * L / q) q := fm_hasDerivAt_scaled q hq hq0
  have hb₁ : HasDerivAt (fun t : ℂ => fm (t ^ 25))
      ((-b * M / q ^ 25) * (25 * q ^ 24)) q := by
    have h := (fm_hasDerivAt_scaled (q ^ 25) h25 (pow_ne_zero 25 hq0)).comp
      q (hasDerivAt_pow 25 q)
    simpa [b, M, Function.comp_def] using h
  have hbeq : (-b * M / q ^ 25) * (25 * q ^ 24) = -25 * b * M / q := by
    have halg (x B T : ℂ) (hx : x ≠ 0) :
        (-B * T / x ^ 25) * (25 * x ^ 24) = -25 * B * T / x := by
      field_simp [hx] <;> ring
    exact halg q b M hq0
  have hb : HasDerivAt (fun t : ℂ => fm (t ^ 25)) (-25 * b * M / q) q := by
    rw [hbeq] at hb₁
    exact hb₁

  -- Differentiate the actual reciprocal identity, not just a pointwise
  -- algebraic equality.  It holds throughout a neighbourhood in the disk.
  have hs : HasDerivAt (fun t : ℂ => 1 / U (t ^ 5) - t - t ^ 2 * U (t ^ 5))
      (-d / u ^ 2 - 1 - (2 * q * u + q ^ 2 * d)) q := by
    have hi := (hasDerivAt_const q (1 : ℂ)).div hd hu0
    have ht := (hi.sub (hasDerivAt_id q)).sub ((hasDerivAt_pow 2 q).mul hd)
    apply ht.congr_deriv
    change (0 * u - 1 * d) / u ^ 2 - 1 -
      (((2 : ℕ) : ℂ) * q ^ (2 - 1 : ℕ) * u + q ^ 2 * d) =
      -d / u ^ 2 - 1 - (2 * q * u + q ^ 2 * d)
    norm_num <;> ring
  have hrec : a = b * s := by
    simpa only [a, b, s, u, RNotes.eulerFunction] using reciprocal_identity q hq
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 q :=
    Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_zero_right] using hq)
  have he : fm =ᶠ[𝓝 q] (fun t : ℂ =>
      fm (t ^ 25) * (1 / U (t ^ 5) - t - t ^ 2 * U (t ^ 5))) := by
    filter_upwards [hball] with t ht
    have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    exact reciprocal_identity t ht'
  have hright : HasDerivAt (fun t : ℂ =>
      fm (t ^ 25) * (1 / U (t ^ 5) - t - t ^ 2 * U (t ^ 5)))
      ((-25 * b * M / q) * s + b *
        (-d / u ^ 2 - 1 - (2 * q * u + q ^ 2 * d))) q := by
    exact hb.mul hs
  have hsame := hright.congr_of_eventuallyEq he
  have hEq : -a * L / q = (-25 * b * M / q) * s +
      b * (-d / u ^ 2 - 1 - (2 * q * u + q ^ 2 * d)) :=
    ha.deriv.symm.trans hsame.deriv

  have hqd : q * d = u * (c / b - 1) := by
    change q * (u * (c / b - 1) / q) = u * (c / b - 1)
    rw [mul_comm q, div_mul_cancel₀ _ hq0]
  have hscaled : -a * L =
      -25 * b * M * s + b * (-(q * d) / u ^ 2 - q -
        (2 * q ^ 2 * u + q ^ 2 * (q * d))) := by
    calc
      -a * L = q * (-a * L / q) := by
        rw [mul_comm q, div_mul_cancel₀ _ hq0]
      _ = q * ((-25 * b * M / q) * s +
          b * (-d / u ^ 2 - 1 - (2 * q * u + q ^ 2 * d))) := by rw [hEq]
      _ = _ := by
        have halg (x B T S D U : ℂ) (hx : x ≠ 0) (hU : U ≠ 0) :
            x * ((-25 * B * T / x) * S +
              B * (-D / U ^ 2 - 1 - (2 * x * U + x ^ 2 * D))) =
            -25 * B * T * S + B * (-(x * D) / U ^ 2 - x -
              (2 * x ^ 2 * U + x ^ 2 * (x * D))) := by
          field_simp [hx, hU] <;> ring
        exact halg q b M s d u hq0 hu0
  have hbalance : -a * L = -25 * a * M + a - c * (1 / u + q ^ 2 * u) := by
    calc
      -a * L = -25 * b * M * s + b * (-(q * d) / u ^ 2 - q -
          (2 * q ^ 2 * u + q ^ 2 * (q * d))) := hscaled
      _ = -25 * (b * s) * M + b * s - c * (1 / u + q ^ 2 * u) := by
        rw [hqd]
        have halg (x B C T U : ℂ) (hB : B ≠ 0) (hU : U ≠ 0) :
            -25 * B * T * (1 / U - x - x ^ 2 * U) +
              B * (-(U * (C / B - 1)) / U ^ 2 - x -
                (2 * x ^ 2 * U + x ^ 2 * (U * (C / B - 1)))) =
            -25 * (B * (1 / U - x - x ^ 2 * U)) * T +
              B * (1 / U - x - x ^ 2 * U) - C * (1 / U + x ^ 2 * U) := by
          field_simp [hB, hU] <;> ring
        exact halg q b c M u hb0 hu0
      _ = _ := by rw [← hrec]
  have hfinal : a * (1 + L - 25 * M) = c * (1 / u + q ^ 2 * u) := by
    linear_combination -hbalance

  rw [rhs_eq_lambert q hq]
  change q * (q * u + 1 / (q * u)) * c / a = 1 + L - 25 * M
  apply (div_eq_iff ha0).2
  calc
    q * (q * u + 1 / (q * u)) * c = c * (1 / u + q ^ 2 * u) := by
      have halg (x U C : ℂ) (hx : x ≠ 0) (hU : U ≠ 0) :
          x * (x * U + 1 / (x * U)) * C = C * (1 / U + x ^ 2 * U) := by
        field_simp [hx, hU] <;> ring
      exact halg q u c hq0 hu0
    _ = a * (1 + L - 25 * M) := hfinal.symm
    _ = (1 + L - 25 * M) * a := by ring

/-- Entry 3.2.5 conditional on the scalar identity. -/
private theorem entry_3_2_5_of_scalar
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hscalar :
      q * (productV q + 1 / productV q) *
        fm (q ^ 5) ^ 5 / fm q = rhs q) :
    Tendsto
      (fun n => q * (vApprox q n + 1 / vApprox q n) *
        fm (q ^ 5) ^ 5 / fm q)
      atTop (nhds (rhs q)) := by
  have hv := vApprox_tendsto_productV q hq
  have hV0 := productV_ne_zero q hq hq0
  have hE0 : fm q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hi : Tendsto
      (fun n : ℕ => (1 : ℂ) / vApprox q n)
      atTop (nhds ((1 : ℂ) / productV q)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).div hv hV0
  have ht : Tendsto
      (fun n : ℕ => q * (vApprox q n + 1 / vApprox q n) *
        fm (q ^ 5) ^ 5 / fm q)
      atTop
      (nhds (q * (productV q + 1 / productV q) *
        fm (q ^ 5) ^ 5 / fm q)) :=
    (((tendsto_const_nhds (x := q)).mul (hv.add hi)).mul
      (tendsto_const_nhds (x := fm (q ^ 5) ^ 5))).div
        (tendsto_const_nhds (x := fm q)) hE0
  simpa only [hscalar] using ht

/-- Entry 3.2.5. -/
theorem entry_3_2_5 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Tendsto (fun n => q * (vApprox q n + 1 / vApprox q n) * fm (q ^ 5) ^ 5 / fm q)
      atTop (nhds (rhs q)) :=
  entry_3_2_5_of_scalar q hq hq0 (productV_lambert q hq hq0)

end RNotes.PartI.Chapter03.Entry_3_2_5


