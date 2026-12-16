-- Prove2me | Definitions.hex_c7.hex_6f.Def_RNotes_PartII_Chapter06_Entry_6_3_10_Proof
-- name    : RNotes_PartII_Chapter06_Entry_6_3_10_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:02:04.807479+00:00
-- url     : https://prove2.me/theorems/c76fd0ca-706f-5e95-a9aa-c9259fb986a5
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_10_Proof
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_10_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_10_Proof of the rnote repository at ff7e780a.

import Definitions.hex_b7.hex_75.Def_RNotes_PartII_Chapter06_Entry_6_3_10
import Definitions.hex_99.hex_ba.Def_RNotes_PartII_Chapter06_Entry_6_3_9_Proof
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.NumberTheory.ModularForms.DedekindEta

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open scoped Topology ComplexConjugate
open Filter

/-!
# Toward a proof of Entry 6.3.10

Andrews--Berndt's own proof of Entry 6.3.10 specializes the already-proven
Entry 6.3.9 (`Entry_6_3_9_Proof.correctedIdentity`/`entry`, valid
unconditionally for every complex `a ≠ 0`) at `a = i`, `q ↦ -q`, then takes
real parts, *assuming `q` is real* (book2.pdf pp. 123--124).

A first attempt at this file explored whether the `a = i` substitution
alone -- with no realness assumption -- might already give Entry 6.3.10 as
a genuine identity of complex functions.  It does not: a direct numerical
check (`(1+i) * (thetaSeries i (-q))` against `partialThetaSeries q`, at a
non-real `q`) shows the two differ by a nonzero amount.  The source's
"assume `q` real, take `Re[...]`" step is mathematically load-bearing, not
a presentational convenience.

This file instead builds the first genuine piece of the real-`q` base
case: a term-by-term identity showing that, for **real** `q`, the real
part of `(1+i)` times Entry 6.3.9's theta-row term (at `a=i`, `q ↦ -q`)
equals Entry 6.3.10's own `partialThetaTerm`, matching the source's
equation (6.3.11) -- but proved directly per term (`(-i)^n *
(-1)^(triangular n)` depends only on the parity of `n`), rather than via
an informal `Re[...]` computation on the full series.

Combined with `Entry_6_3_10.hasDerivAt_psi` / `hasDerivAt_partialThetaSeries`
/ `hasDerivAt_correctionSeries` / `hasDerivAt_leftSeries` (already proved),
the remaining steps to close Entry 6.3.10 are: (1) the analogous term
identity for the cubic/correction row (source eq. (6.3.12)), (2) summing
both term identities into series identities for real `q`, (3) assembling
the real-`q` version of `literalStatement` from
`Entry_6_3_9_Proof.entry`/`correctedIdentity`, and (4) extending to the
full complex disk via `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`.
None of that final assembly is done here.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_10_Proof

open RNotes RNotes.PartII.Chapter06

/-- `(-i)^n * (-1)^(triangular n)` depends only on the parity of `n`: it is
`1` for even `n` and `i` for odd `n`.  Proved by strong induction stepping
`n` by 2, using that `triangular (n+2) - triangular n = 2n+3` is odd. -/
private theorem key_unit (n : ℕ) :
    (-Complex.I) ^ n * (-1 : ℂ) ^ (RNotesQseries.triangular n) =
      if Even n then 1 else Complex.I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => norm_num
    | 1, _ => norm_num [RNotesQseries.triangular]
    | (m+2), ih =>
      have hrec := ih m (by omega)
      have htri : RNotesQseries.triangular (m+2) =
          RNotesQseries.triangular m + (2*m+3) := by
        rw [show m+2 = (m+1)+1 from rfl, RNotesQseries.triangular_succ,
          RNotesQseries.triangular_succ]
        omega
      rw [htri, pow_add, pow_add]
      rw [show (-Complex.I)^2 = (-1:ℂ) by rw [neg_pow]; simp [Complex.I_sq]]
      rw [show (-1:ℂ)^(2*m+3) = -1 by
        rw [pow_add, pow_mul]; norm_num]
      rw [show (-Complex.I)^m * (-1:ℂ) *
          ((-1:ℂ)^(RNotesQseries.triangular m) * (-1)) =
          (-Complex.I)^m * (-1:ℂ)^(RNotesQseries.triangular m) by ring]
      rw [hrec]
      have hpar : Even (m+2) ↔ Even m := by
        constructor <;> intro h <;> [skip; skip] <;>
          simp_all [Nat.even_add_one, parity_simps]
      by_cases he : Even m
      · rw [if_pos he, if_pos (hpar.mpr he)]
      · rw [if_neg he, if_neg (fun h => he (hpar.mp h))]

/-- The real part of `(1+i) * (-i)^n * (-1)^(triangular n)` is exactly
`(-1)^n`, for every `n` (matching source equation (6.3.11) term by term). -/
private theorem re_one_add_I_mul_key_unit (n : ℕ) :
    ((1 + Complex.I) * ((-Complex.I) ^ n *
      (-1 : ℂ) ^ (RNotesQseries.triangular n))).re = (-1 : ℝ) ^ n := by
  rw [key_unit]
  rcases Nat.even_or_odd n with he | ho
  · rw [if_pos he]; simp [he.neg_one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]; simp [ho.neg_one_pow]

/-- For real `q`, the real part of `(1+i)` times Entry 6.3.9's theta-row
term at `a=i, q -> -q` is exactly Entry 6.3.10's own `partialThetaTerm`.
This is source equation (6.3.11), proved term by term rather than by an
informal `Re[...]` computation on the whole series. -/
theorem re_theta_term_eq (q : ℝ) (n : ℕ) :
    ((1 + Complex.I) * Entry_6_3_9.thetaTerm Complex.I (-(q:ℂ)) n).re =
      (Entry_6_3_10.partialThetaTerm (q:ℂ) n).re := by
  unfold Entry_6_3_9.thetaTerm Entry_6_3_10.partialThetaTerm
  set e := n*(n+1)/2 with he_def
  rw [show (-(Complex.I:ℂ)) = -Complex.I from rfl,
    show (-(q:ℂ))^e = (-1:ℂ)^e * (q:ℂ)^e from by rw [← neg_one_mul, mul_pow],
    show (1 + Complex.I) * ((-Complex.I)^n * ((-1:ℂ)^e * (q:ℂ)^e)) =
      ((1 + Complex.I) * ((-Complex.I)^n * (-1:ℂ)^e)) * (q:ℂ)^e
      from by ring]
  rw [Complex.mul_re]
  have hqreal : ((q:ℂ)^e).im = 0 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  have hqreal_re : ((q:ℂ)^e).re = q^e := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hetri : e = RNotesQseries.triangular n := by
    rw [he_def, RNotesQseries.triangular]
  rw [hqreal, hetri, re_one_add_I_mul_key_unit, ← hetri, hqreal_re]
  have hcast : ((-1:ℂ)) = ((-1:ℝ):ℂ) := by norm_num
  have hm1re : ((-1:ℂ)^n).re = (-1:ℝ)^n := by
    rw [hcast, ← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have hm1im : ((-1:ℂ)^n).im = 0 := by
    rw [hcast, ← Complex.ofReal_pow]; exact Complex.ofReal_im _
  rw [mul_zero, sub_zero, Complex.mul_re, hm1re, hm1im, hqreal_re, hqreal]
  ring

/-! ## The cubic/correction row (source equation (6.3.12))

The odd-index cubic term needs a genuine *pair* identity, not a per-term
one: `i^(3n+1)` alone does not resolve by parity the way `(-i)^n *
(-1)^(triangular n)` did for the theta row.  Splitting `n = 2m` and
`n = 2m+1` and computing each real part separately, the two contributions
combine into exactly one instance of Entry 6.3.10's `correctionTerm`. -/

private theorem i_pow_4m (m : ℕ) : Complex.I^(4*m) = 1 := by
  rw [pow_mul, Complex.I_pow_four, one_pow]

private theorem i_pow_6m1 (m : ℕ) : Complex.I^(6*m+1) = (-1:ℂ)^m * Complex.I := by
  rw [show 6*m+1 = 4*m + (2*m+1) from by ring, pow_add, i_pow_4m, one_mul]
  rw [pow_add, pow_mul, Complex.I_sq, pow_one]

private theorem i_pow_6m4 (m : ℕ) : Complex.I^(6*m+4) = (-1:ℂ)^m := by
  rw [show 6*m+4 = 4*m + (2*m+4) from by ring, pow_add, i_pow_4m, one_mul]
  rw [show 2*m+4 = 2*m+4 from rfl, pow_add, pow_mul, Complex.I_sq]
  norm_num

private theorem re_cubic_even (q : ℝ) (m : ℕ) :
    (Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) (2*m)).re =
      -(q * ((-1:ℝ)^m * q^(12*m^2+8*m))) := by
  unfold Entry_6_3_9.cubicTerm
  have e1 : (-(q:ℂ))^(3*(2*m)^2+2*(2*m)) = ((q^(12*m^2+4*m) : ℝ) : ℂ) := by
    rw [show 3*(2*m)^2+2*(2*m) = 12*m^2+4*m from by ring,
      neg_pow, Even.neg_one_pow ⟨6*m^2+2*m, by ring⟩, one_mul, Complex.ofReal_pow]
  have e2 : (-(q:ℂ))^(2*(2*m)+1) = ((-(q^(4*m+1)) : ℝ) : ℂ) := by
    rw [show 2*(2*m)+1 = 4*m+1 from by ring,
      neg_pow, Odd.neg_one_pow ⟨2*m, by ring⟩, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  rw [show Complex.I * (Complex.I^(3*(2*m)) * (-(q:ℂ))^(3*(2*m)^2+2*(2*m)) *
        (1 - Complex.I*(-(q:ℂ))^(2*(2*m)+1))) =
      Complex.I^(3*(2*m)+1) * (-(q:ℂ))^(3*(2*m)^2+2*(2*m)) *
        (1 - Complex.I*(-(q:ℂ))^(2*(2*m)+1)) from by ring,
    show 3*(2*m)+1 = 6*m+1 from by ring, i_pow_6m1, e1, e2]
  have hm1 : ((-1:ℂ)^m) = (((-1:ℝ)^m : ℝ):ℂ) := by push_cast; ring
  rw [hm1]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem re_cubic_odd (q : ℝ) (m : ℕ) :
    (Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) (2*m+1)).re =
      -(q * ((-1:ℝ)^m * q^(12*m^2+16*m+4))) := by
  unfold Entry_6_3_9.cubicTerm
  have e1 : (-(q:ℂ))^(3*(2*m+1)^2+2*(2*m+1)) = ((-(q^(12*m^2+16*m+5)) : ℝ) : ℂ) := by
    rw [show 3*(2*m+1)^2+2*(2*m+1) = 12*m^2+16*m+5 from by ring,
      neg_pow, Odd.neg_one_pow ⟨6*m^2+8*m+2, by ring⟩, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  have e2 : (-(q:ℂ))^(2*(2*m+1)+1) = ((-(q^(4*m+3)) : ℝ) : ℂ) := by
    rw [show 2*(2*m+1)+1 = 4*m+3 from by ring,
      neg_pow, Odd.neg_one_pow ⟨2*m+1, by ring⟩, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  rw [show Complex.I * (Complex.I^(3*(2*m+1)) * (-(q:ℂ))^(3*(2*m+1)^2+2*(2*m+1)) *
        (1 - Complex.I*(-(q:ℂ))^(2*(2*m+1)+1))) =
      Complex.I^(3*(2*m+1)+1) * (-(q:ℂ))^(3*(2*m+1)^2+2*(2*m+1)) *
        (1 - Complex.I*(-(q:ℂ))^(2*(2*m+1)+1)) from by ring,
    show 3*(2*m+1)+1 = 6*m+4 from by ring, i_pow_6m4, e1, e2]
  have hm1 : ((-1:ℂ)^m) = (((-1:ℝ)^m : ℝ):ℂ) := by push_cast; ring
  rw [hm1]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For real `q`, the sum of the real parts of `i * cubicTerm(i,-q,2m)`
and `i * cubicTerm(i,-q,2m+1)` equals `-q` times Entry 6.3.10's own
`correctionTerm m`.  This is source equation (6.3.12), proved by an
explicit even/odd split and per-branch computation rather than an
informal `Re[...]` on the whole series. -/
theorem re_cubic_pair (q : ℝ) (m : ℕ) :
    (Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) (2*m)).re +
      (Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) (2*m+1)).re =
      -(q * (Entry_6_3_10.correctionTerm (q:ℂ) m).re) := by
  rw [re_cubic_even, re_cubic_odd]
  unfold Entry_6_3_10.correctionTerm
  have hcast : ((-1:ℂ)^m * (q:ℂ)^(12*m^2+8*m) * (1+(q:ℂ)^(8*m+4))) =
      (((-1:ℝ)^m * q^(12*m^2+8*m) * (1+q^(8*m+4)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.ofReal_re]
  ring

/-! ## Summing the theta row into a series identity -/

/-- The term identity `re_theta_term_eq` summed over `n`, using
`Complex.re_tsum` (valid since both sides' underlying series are
summable, matching the shape already established for `thetaTerm`). This
is the series-level form of source equation (6.3.11). -/
theorem re_theta_series_eq (q : ℝ) (hq : ‖(q:ℂ)‖ < 1) :
    ((1 + Complex.I) * Entry_6_3_9.thetaSeries Complex.I (-(q:ℂ))).re =
      (Entry_6_3_10.partialThetaSeries (q:ℂ)).re := by
  have hsum : Summable (Entry_6_3_9.thetaTerm Complex.I (-(q:ℂ))) :=
    Entry_6_3_9_Proof.thetaTerm_summable Complex.I (-(q:ℂ)) (by simpa using hq)
  unfold Entry_6_3_9.thetaSeries
  rw [← tsum_mul_left, Complex.re_tsum (hsum.mul_left (1+Complex.I))]
  unfold Entry_6_3_10.partialThetaSeries
  have hsum2 : Summable (Entry_6_3_10.partialThetaTerm (q:ℂ)) := by
    have := Entry_6_3_9_Proof.thetaTerm_summable 1 (q:ℂ) (by simpa using hq)
    apply this.congr
    intro n
    unfold Entry_6_3_9.thetaTerm Entry_6_3_10.partialThetaTerm
    norm_num
  rw [Complex.re_tsum hsum2]
  apply tsum_congr
  exact re_theta_term_eq q

/-! ## Summing the cubic row into a series identity -/

private theorem summable_complex_re {ι : Type*} {f : ι → ℂ} (hf : Summable f) :
    Summable (fun n => (f n).re) := by
  simpa [Function.comp] using hf.mapL Complex.reCLM

private theorem correctionTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Entry_6_3_10.correctionTerm q) := by
  have hgeom : Summable (fun m : ℕ => 2 * (‖q‖^8)^m) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (by positivity)
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  apply Summable.of_norm_bounded hgeom
  intro m
  unfold Entry_6_3_10.correctionTerm
  have hone : ‖(1:ℂ)+q^(8*m+4)‖ ≤ 2 := by
    calc ‖(1:ℂ)+q^(8*m+4)‖ ≤ ‖(1:ℂ)‖ + ‖q^(8*m+4)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
          rw [norm_one, norm_pow]
          have : ‖q‖^(8*m+4) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
          linarith
      _ = 2 := by norm_num
  have hqexp : ‖q‖^(12*m^2+8*m) ≤ (‖q‖^8)^m := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [sq_nonneg m])
  calc ‖(-1:ℂ)^m * q^(12*m^2+8*m) * (1+q^(8*m+4))‖
      = ‖(-1:ℂ)^m‖ * ‖q^(12*m^2+8*m)‖ * ‖(1:ℂ)+q^(8*m+4)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ 1 * (‖q‖^8)^m * 2 := by
        rw [show ‖(-1:ℂ)^m‖ = 1 from by rw [norm_pow]; norm_num, norm_pow]
        gcongr
    _ = 2 * (‖q‖^8)^m := by ring

set_option maxHeartbeats 1000000 in
/-- The pair identity `re_cubic_pair` summed over `m`, using the even/odd
tsum split (`tsum_even_add_odd`) and `Complex.re_tsum`. This is the
series-level form of source equation (6.3.12). -/
theorem re_cubic_series_eq (q : ℝ) (hq : ‖(q:ℂ)‖ < 1) :
    (Complex.I * Entry_6_3_9.cubicSeries Complex.I (-(q:ℂ))).re =
      -(q * (Entry_6_3_10.correctionSeries (q:ℂ)).re) := by
  have hqneg : ‖(-(q:ℂ))‖ < 1 := by simpa using hq
  have hs : Summable (Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ))) :=
    Entry_6_3_9_Proof.cubicTerm_summable Complex.I (-(q:ℂ)) hqneg
  have hsI : Summable (fun n => Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) n) :=
    hs.mul_left Complex.I
  have he : Summable (fun m : ℕ => Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) (2*m)) :=
    hsI.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun m : ℕ => Complex.I * Entry_6_3_9.cubicTerm Complex.I (-(q:ℂ)) (2*m+1)) :=
    hsI.comp_injective (fun _ _ h => by omega)
  have hcorr : Summable (Entry_6_3_10.correctionTerm (q:ℂ)) := correctionTerm_summable q hq
  unfold Entry_6_3_9.cubicSeries
  rw [← tsum_mul_left, Complex.re_tsum hsI, ← tsum_even_add_odd (summable_complex_re he) (summable_complex_re ho),
    ← (summable_complex_re he).tsum_add (summable_complex_re ho)]
  unfold Entry_6_3_10.correctionSeries
  rw [Complex.re_tsum hcorr, ← tsum_mul_left, ← tsum_neg]
  apply tsum_congr
  intro m
  have := re_cubic_pair q m
  linarith [this]

/-! ## The substituted domain hypothesis -/

/-- `Entry_6_3_9.LiteralAdmissible` holds at the substitution `a=i,
q -> -q` whenever the printed disk condition holds for `q`. Both
denominator families reduce to a shift by `i*q^2` (up to sign), whose
norm equals `‖q‖^2 < 1`, matching `‖q^2‖ < 1`. Holds for every complex
`q`, not just real `q`: no step in the argument uses realness. -/
theorem literalAdmissible_i_negq (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_9.LiteralAdmissible Complex.I (-q) := by
  have hq2 : ‖(-q)^2‖ < 1 := by
    rw [norm_pow, norm_neg]
    exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hnegIq2 : ‖(-Complex.I) * (-q)^2‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hq2
  have hIq2 : ‖Complex.I * (-q)^2‖ < 1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hq2
  have heq : -((-q)^2/Complex.I) = Complex.I * (-q)^2 := by
    have hI : Complex.I⁻¹ = -Complex.I := Complex.inv_I
    rw [div_eq_mul_inv, hI]
    ring
  refine ⟨fun n => ?_, fun n => ?_, ?_, ?_⟩
  · exact finiteQPoch_ne_zero_of_norm_lt_one _ _ hnegIq2 hq2 n
  · rw [heq]; exact finiteQPoch_ne_zero_of_norm_lt_one _ _ hIq2 hq2 n
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hnegIq2 hq2
  · rw [heq]; exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hIq2 hq2

/-! ## Normalizing `psi` as a q-Pochhammer ratio -/

/-- `Entry_6_3_10.psi` agrees with the canonical `psi` of Entry 1.6.6, which
is itself the Gauss product `qPoch(q^2,q^2)/qPoch(q,q^2)` (via
`Entry_1_6_6.psi_eq_theta` and the Jacobi triple product). -/
theorem psi_eq_product (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Entry_6_3_10.psi q = qPochhammerInfinity (q^2) (q^2) / qPochhammerInfinity q (q^2) := by
  have hpsi_eq : Entry_6_3_10.psi q = PartII.Chapter01.Entry_1_6_6.psi q := by
    unfold Entry_6_3_10.psi Entry_6_3_10.psiTerm
      PartII.Chapter01.Entry_1_6_6.psi PartII.Chapter01.Entry_1_6_6.psiTerm
    apply tsum_congr
    intro n
    unfold RNotesQseries.triangular
    rfl
  rw [hpsi_eq, PartII.Chapter01.Entry_1_6_6.psi_eq_theta]
  have hq4 : ‖q^3 * q‖ < 1 := by
    rw [show q^3*q = q^4 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct (q^3) q (pow_ne_zero 3 hq0) hq0 hq4,
    PartII.Chapter01.Entry_1_6_6.thetaProduct_eq_gaussProduct q hq]
  have hqq : qPochhammerInfinity q q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have h1 : qPochhammerInfinity q q * qPochhammerInfinity (-q) q =
      qPochhammerInfinity (q^2) (q^2) := qPochhammerInfinity_mul_neg q q hq
  have h2 : qPochhammerInfinity q q =
      qPochhammerInfinity q (q^2) * qPochhammerInfinity (q^2) (q^2) := by
    have := qPochhammerInfinity_even_odd q q hq
    rwa [show q*q = q^2 by ring] at this
  have hqq2 : qPochhammerInfinity q (q^2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · exact hq
    · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqsq2 : qPochhammerInfinity (q^2) (q^2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one <;>
      (rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  rw [eq_div_iff hqq2]
  have h3 : qPochhammerInfinity q (q^2) * qPochhammerInfinity (q^2) (q^2) *
      qPochhammerInfinity (-q) q = qPochhammerInfinity (q^2) (q^2) := by
    rw [← h2]; exact h1
  linear_combination h3

/-- The normalization identity needed to match Entry 6.3.10's product side:
rewriting `Entry_6_3_10.psi q` as a ratio of q-Pochhammer symbols compatible
with the `q^2`/`q^4`/`q^8` scale used by `leftSeries`/`rightSeries`. -/
theorem qPoch_ratio_eq_psi_ratio (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-q) (q^2) / qPochhammerInfinity (-(q^4)) (q^4) =
      Entry_6_3_10.psi q / qPochhammerInfinity (q^8) (q^8) := by
  rw [psi_eq_product q hq0 hq]
  have hq2 : ‖q^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hne1 : qPochhammerInfinity q (q^2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hq2
  have hne2 : qPochhammerInfinity (-(q^4)) (q^4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-(q^4)) (q^4) (by rwa [norm_neg]) hq4
  have hne3 : qPochhammerInfinity (q^2) (q^2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q^2) (q^2) hq2 hq2
  have hmulneg1 : qPochhammerInfinity q (q^2) * qPochhammerInfinity (-q) (q^2) =
      qPochhammerInfinity (q^2) (q^4) := by
    have := qPochhammerInfinity_mul_neg q (q^2) hq2
    rwa [show (q^2)^2 = q^4 by ring] at this
  have hmulneg2 : qPochhammerInfinity (q^4) (q^4) * qPochhammerInfinity (-(q^4)) (q^4) =
      qPochhammerInfinity (q^8) (q^8) := by
    have h48 := qPochhammerInfinity_mul_neg (q^4) (q^4) hq4
    rw [show ((q^4):ℂ)^2 = q^8 from by ring] at h48
    exact h48
  have heo : qPochhammerInfinity (q^2) (q^2) =
      qPochhammerInfinity (q^2) (q^4) * qPochhammerInfinity (q^4) (q^4) := by
    have h24 := qPochhammerInfinity_even_odd (q^2) (q^2) hq2
    rw [show ((q^2:ℂ))^2 = q^4 from by ring, show (q^2:ℂ)*(q^2) = q^4 from by ring] at h24
    exact h24
  have hne4 : qPochhammerInfinity (q^2) (q^4) ≠ 0 := by
    intro hc
    apply hne3
    rw [heo, hc, zero_mul]
  have hq8 : ‖q^8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hne5 : qPochhammerInfinity (q^8) (q^8) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q^8) (q^8) hq8 hq8
  rw [heo, div_div, div_eq_div_iff hne2 (mul_ne_zero hne1 hne5)]
  linear_combination
    qPochhammerInfinity (q^8) (q^8) * hmulneg1 - qPochhammerInfinity (q^2) (q^4) * hmulneg2

/-! ## The left series under the `a = i, q -> -q` substitution -/

/-- Entry 6.3.9's `leftTerm` at `a = i`, `q -> -q` is literally Entry
6.3.10's own `leftTerm`: substituting doubles every exponent so `(-q)^2`
and `(-q)^(2n)` collapse to `q^2`/`q^(2n)`, and the two denominator
families `(-i q^2; q^2)_n` and `(i q^2; q^2)_n` combine via
`finiteQPoch_mul_neg` into `(-q^4; q^4)_n`.  This holds for every complex
`q`, with no realness hypothesis. -/
theorem leftTerm_eq (q : ℂ) (n : ℕ) :
    Entry_6_3_9.leftTerm Complex.I (-q) n = Entry_6_3_10.leftTerm q n := by
  unfold Entry_6_3_9.leftTerm Entry_6_3_10.leftTerm
  have hq2 : ((-q) ^ 2 : ℂ) = q ^ 2 := by ring
  have hpow : ((-q) ^ (2 * n) : ℂ) = q ^ (2 * n) := by
    rw [pow_mul, pow_mul, hq2]
  rw [hq2, hpow]
  have hnum1 : (-Complex.I * q ^ 2 : ℂ) = -(Complex.I * q ^ 2) := by ring
  have hnum2 : (-(q ^ 2 / Complex.I) : ℂ) = Complex.I * q ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  rw [hnum1, hnum2]
  have hden := finiteQPoch_mul_neg (Complex.I * q ^ 2) (q ^ 2) n
  rw [show ((Complex.I * q ^ 2) ^ 2 : ℂ) = -q ^ 4 by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (q ^ 4) * hI2,
      show ((q ^ 2 : ℂ)) ^ 2 = q ^ 4 by ring] at hden
  rw [show Upstream.finiteQPoch (-(Complex.I * q ^ 2)) (q ^ 2) n *
        Upstream.finiteQPoch (Complex.I * q ^ 2) (q ^ 2) n =
      Upstream.finiteQPoch (Complex.I * q ^ 2) (q ^ 2) n *
        Upstream.finiteQPoch (-(Complex.I * q ^ 2)) (q ^ 2) n from mul_comm _ _,
    hden]

/-- Series-level form of `leftTerm_eq`: no summability hypothesis is
needed since the two series have termwise-equal summands. -/
theorem leftSeries_eq (q : ℂ) :
    Entry_6_3_9.leftSeries Complex.I (-q) = Entry_6_3_10.leftSeries q := by
  unfold Entry_6_3_9.leftSeries Entry_6_3_10.leftSeries
  exact tsum_congr (leftTerm_eq q)

/-! ## Real-axis assembly

The following theorem assembles the real-q base case of Entry 6.3.10 from
Entry 6.3.9 at `a = i`, `q ↦ -q`.  We assume `q ≠ 0` temporarily to match
the hypothesis of `qPoch_ratio_eq_psi_ratio`; the punctured real interval
is still an accumulation set for the later identity-theorem step.
-/

/-- Normalize the substituted cubic coefficient from Entry 6.3.9.

When substituting `a = i`, `q ↦ -q` into Entry 6.3.9, the cubic term has
coefficient `I * qPoch(-q; q^2) / (qPoch(-I*q^2; q^2) * qPoch(I*q^2; q^2))`.
This lemma collapses the denominator and applies the normalization identity.
-/
private theorem substituted_cubic_coefficient
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Complex.I * qPochhammerInfinity (-q) (q^2) /
        (qPochhammerInfinity (-Complex.I * q^2) (q^2) *
          qPochhammerInfinity (Complex.I * q^2) (q^2)) =
      Complex.I * (Entry_6_3_10.psi q / qPochhammerInfinity (q^8) (q^8)) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hden0 := qPochhammerInfinity_mul_neg
    (Complex.I * q^2) (q^2) hq2

  have hI2 : (Complex.I * q^2) ^ 2 = -(q^4) := by
    calc
      (Complex.I * q^2) ^ 2 = Complex.I ^ 2 * q^4 := by ring
      _ = -(q^4) := by rw [Complex.I_sq]; ring

  have hq4 : ((q^2 : ℂ)) ^ 2 = q^4 := by ring
  have hnegI : -(Complex.I * q^2) = -Complex.I * q^2 := by ring

  rw [hnegI, hI2, hq4] at hden0

  have hden :
      qPochhammerInfinity (-Complex.I * q^2) (q^2) *
          qPochhammerInfinity (Complex.I * q^2) (q^2) =
        qPochhammerInfinity (-(q^4)) (q^4) := by
    simpa [mul_comm] using hden0

  calc
    Complex.I * qPochhammerInfinity (-q) (q^2) /
        (qPochhammerInfinity (-Complex.I * q^2) (q^2) *
          qPochhammerInfinity (Complex.I * q^2) (q^2))
        = Complex.I *
            (qPochhammerInfinity (-q) (q^2) /
              qPochhammerInfinity (-(q^4)) (q^4)) := by
            rw [hden, mul_div_assoc]
    _ = Complex.I *
          (Entry_6_3_10.psi q /
            qPochhammerInfinity (q^8) (q^8)) := by
          rw [qPoch_ratio_eq_psi_ratio q hq0 hq]

/-! ### Real-valued lemmas

To convert the real-part equality into a full complex equality on the real axis,
we need to show that all Entry 6.3.10 quantities are real-valued for real input.
-/

/-- Helper: if every term of a series is real, the sum is real. -/
private theorem tsum_im_eq_zero_of_forall_im_eq_zero
    (f : ℕ → ℂ) (h : ∀ n, (f n).im = 0) :
    (∑' n : ℕ, f n).im = 0 := by
  have hc : conj (∑' n : ℕ, f n) = ∑' n : ℕ, f n := by
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro n
    apply Complex.ext
    · simp
    · simp [h n]
  have hi := congrArg Complex.im hc
  simp [Complex.conj_im] at hi
  linarith

/-- `ψ(q)` is real for real `q`. -/
private theorem psi_im_ofReal (q : ℝ) (hq : ‖(q : ℂ)‖ < 1) :
    (Entry_6_3_10.psi (q : ℂ)).im = 0 := by
  unfold Entry_6_3_10.psi
  apply tsum_im_eq_zero_of_forall_im_eq_zero
  intro n
  unfold Entry_6_3_10.psiTerm
  rw [← Complex.ofReal_pow]
  exact Complex.ofReal_im _

/-- `partialThetaSeries` is real for real `q`. -/
private theorem partialThetaSeries_im_ofReal
    (q : ℝ) (hq : ‖(q : ℂ)‖ < 1) :
    (Entry_6_3_10.partialThetaSeries (q : ℂ)).im = 0 := by
  unfold Entry_6_3_10.partialThetaSeries
  apply tsum_im_eq_zero_of_forall_im_eq_zero
  intro n
  unfold Entry_6_3_10.partialThetaTerm
  have hm1 : ((-1 : ℂ)^n).im = 0 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  have hpow : ((q : ℂ) ^ (n * (n + 1) / 2)).im = 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  simp [Complex.mul_im, hm1, hpow]

/-- `correctionSeries` is real for real `q`. -/
private theorem correctionSeries_im_ofReal
    (q : ℝ) (hq : ‖(q : ℂ)‖ < 1) :
    (Entry_6_3_10.correctionSeries (q : ℂ)).im = 0 := by
  unfold Entry_6_3_10.correctionSeries
  apply tsum_im_eq_zero_of_forall_im_eq_zero
  intro n
  unfold Entry_6_3_10.correctionTerm
  have h1 : ((q : ℂ) ^ (12*n^2 + 8*n)).im = 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  have h2 : ((q : ℂ) ^ (8*n + 4)).im = 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  have hm1 : ((-1 : ℂ)^n).im = 0 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  simp [Complex.mul_im, Complex.add_im, h1, h2, hm1]

/-- Finite q-Pochhammer is real for real parameters. -/
private theorem finiteQPoch_im_ofReal (a q : ℝ) (n : ℕ) :
    (Upstream.finiteQPoch (a : ℂ) (q : ℂ) n).im = 0 := by
  induction n with
  | zero =>
      simp [Upstream.finiteQPoch_zero]
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ]
      have hpow : ((q : ℂ)^n).im = 0 := by
        rw [← Complex.ofReal_pow]
        exact Complex.ofReal_im _
      simp [Complex.mul_im, Complex.sub_im, ih, hpow]

/-- Each term of `leftSeries` is real for real `q`. -/
private theorem leftTerm_im_ofReal (q : ℝ) (n : ℕ) :
    (Entry_6_3_10.leftTerm (q : ℂ) n).im = 0 := by
  unfold Entry_6_3_10.leftTerm

  have hnum0 := finiteQPoch_im_ofReal (-q) (q^2) n
  have hden0 := finiteQPoch_im_ofReal (-(q^4)) (q^4) n

  have hnum :
      (Upstream.finiteQPoch (-(q : ℂ)) ((q : ℂ)^2) n).im = 0 := by
    simpa using hnum0

  have hden :
      (Upstream.finiteQPoch (-((q : ℂ)^4)) ((q : ℂ)^4) n).im = 0 := by
    simpa using hden0

  have hpow : ((q : ℂ) ^ (2 * n)).im = 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_im _

  simp only [Complex.div_im, Complex.mul_im]
  rw [hnum, hden, hpow]
  simp

/-- `leftSeries` is real for real `q`. -/
private theorem leftSeries_im_ofReal
    (q : ℝ) (hq : ‖(q : ℂ)‖ < 1) :
    (Entry_6_3_10.leftSeries (q : ℂ)).im = 0 := by
  unfold Entry_6_3_10.leftSeries
  apply tsum_im_eq_zero_of_forall_im_eq_zero
  intro n
  exact leftTerm_im_ofReal q n

/-- `qPochhammerInfinity` is real for real parameters. -/
private theorem qPochhammerInfinity_im_ofReal (a q : ℝ) (hq : |q| < 1) :
    (qPochhammerInfinity (a : ℂ) (q : ℂ)).im = 0 := by
  -- Get the convergence as HasProd (QPochhammerConverges is just an alias for HasProd)
  have hconv : HasProd (qPochhammerFactor (a : ℂ) (q : ℂ)) (qPochhammerInfinity (a : ℂ) (q : ℂ)) :=
    qPochhammer_converges (a : ℂ) (q : ℂ) (by
      simpa [Complex.norm_real] using hq)
  -- Each factor is real for real parameters
  have hfactor : ∀ n : ℕ, conj (qPochhammerFactor (a : ℂ) (q : ℂ) n) =
      qPochhammerFactor (a : ℂ) (q : ℂ) n := by
    intro n
    unfold qPochhammerFactor
    simp [star_sub, star_mul, Complex.conj_ofReal]
  -- Conjugation maps the product to the product of conjugates
  have hconj_prod : HasProd
      (fun n => conj (qPochhammerFactor (a : ℂ) (q : ℂ) n))
      (conj (qPochhammerInfinity (a : ℂ) (q : ℂ))) := by
    apply HasProd.map hconv (starRingEnd ℂ)
    exact Complex.continuous_conj
  -- Replace conjugated factors with original factors
  have hconj_prod' : HasProd
      (qPochhammerFactor (a : ℂ) (q : ℂ))
      (conj (qPochhammerInfinity (a : ℂ) (q : ℂ))) :=
    hconj_prod.congr_fun (fun n => (hfactor n).symm)
  -- Uniqueness of limits: the conjugated product equals the original
  have hconj : conj (qPochhammerInfinity (a : ℂ) (q : ℂ)) =
      qPochhammerInfinity (a : ℂ) (q : ℂ) :=
    HasProd.unique hconj_prod' hconv
  -- A complex number equal to its conjugate is real
  have him : (qPochhammerInfinity (a : ℂ) (q : ℂ)).im = 0 := by
    have h := congr_arg Complex.im hconj
    simp [Complex.conj_im] at h
    linarith
  exact him

/-- For real nonzero `q` with `‖q‖ < 1`, Entry 6.3.10's literal statement holds. -/
theorem literalStatement_of_real_nonzero
    (q : ℝ) (hq0 : q ≠ 0) (hq : ‖(q : ℂ)‖ < 1) :
    Entry_6_3_10.literalStatement (q : ℂ) := by
  -- Domain hypothesis for Entry 6.3.9
  have hdom : Entry_6_3_9.printedDomain Complex.I (-(q : ℂ)) := by
    constructor
    · simpa using hq
    · norm_num
  -- Regularity (denominators nonvanishing)
  have hreg : Entry_6_3_9.LiteralAdmissible Complex.I (-(q : ℂ)) :=
    literalAdmissible_i_negq (q : ℂ) (by simpa using hq)
  -- The Entry 6.3.9 identity at a = i, q ↦ -q
  have h39 := Entry_6_3_9_Proof.entry Complex.I (-(q : ℂ)) hdom hreg
  unfold Entry_6_3_9.literalStatement at h39
  -- Replace leftSeries with Entry 6.3.10's version
  rw [leftSeries_eq] at h39
  -- Normalize (-q)^2 to q^2
  have hneg2 : (-(q : ℂ)) ^ 2 = (q : ℂ) ^ 2 := by ring
  rw [hneg2] at h39
  -- Normalize -(q^2 / i) to i * q^2
  have hneg_div : -((q : ℂ) ^ 2 / Complex.I) = Complex.I * (q : ℂ) ^ 2 := by
    field_simp [Complex.ext_iff, Complex.I_ne_zero]
    <;> ring
    <;> simp [Complex.ext_iff, Complex.I_re, Complex.I_im]
    <;> norm_num
  rw [hneg_div] at h39
  -- Normalize the cubic coefficient using the helper
  have hcoeff := substituted_cubic_coefficient (q : ℂ) (by exact_mod_cast hq0) hq
  rw [hcoeff] at h39
  -- Take real parts
  have hre := congrArg Complex.re h39
  -- Simplify using the series identities
  have htheta := re_theta_series_eq q hq
  have hcubic := re_cubic_series_eq q hq
  -- First derive |q^8| < 1 explicitly (needed for hre' and later)
  have hqR : |q| < 1 := by
    simpa [Complex.norm_real] using hq
  have hq8R : |q^8| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hqR (by norm_num)
  -- The scalar multiplying `I * cubicSeries` is real on the real axis.
  set D : ℂ := qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8) with hD_def
  set A : ℂ := Entry_6_3_10.psi (q : ℂ) / D with hA_def

  have hpsi_im : (Entry_6_3_10.psi (q : ℂ)).im = 0 :=
    psi_im_ofReal q hq

  have hD_im : D.im = 0 := by
    rw [hD_def]
    convert qPochhammerInfinity_im_ofReal (q^8) (q^8) hq8R using 1 <;> (try rfl)
    · simp [Complex.ofReal_pow]

  have hA_im : A.im = 0 := by
    rw [hA_def, hD_def]
    rw [Complex.div_im]
    rw [hpsi_im, hD_im]
    simp

  have hre' : (Entry_6_3_10.leftSeries (q : ℂ)).re =
      (Entry_6_3_10.partialThetaSeries (q : ℂ)).re +
        (q : ℂ).re *
          (Entry_6_3_10.psi (q : ℂ) /
            qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8)).re *
          (Entry_6_3_10.correctionSeries (q : ℂ)).re := by
    -- Reassociate the cubic factor so `hcubic` can match `I * cubicSeries`.
    have hre0 := hre
    rw [show
      Complex.I * (Entry_6_3_10.psi (q : ℂ) / qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8)) *
        Entry_6_3_9.cubicSeries Complex.I (-(q : ℂ)) =
        (Entry_6_3_10.psi (q : ℂ) / qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8)) *
          (Complex.I * Entry_6_3_9.cubicSeries Complex.I (-(q : ℂ))) by
          ring] at hre0
    have hscalar_im : (Entry_6_3_10.psi (q : ℂ) / qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8)).im = 0 := by
      rw [Complex.div_im]
      rw [hpsi_im, hD_im]
      simp
    simp_all [Complex.mul_re, Complex.sub_re, Complex.add_re]
    ring_nf

  unfold Entry_6_3_10.literalStatement
  apply Complex.ext
  · -- Real coordinate
    have hq_im : ((q : ℂ)).im = 0 := Complex.ofReal_im q
    have hD_im2 :
        (qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8)).im = 0 := by
      convert qPochhammerInfinity_im_ofReal (q^8) (q^8) hq8R using 1 <;> (try rfl)
      · simp [Complex.ofReal_pow]
    have hpsi_im2 : (Entry_6_3_10.psi (q : ℂ)).im = 0 :=
      psi_im_ofReal q hq
    have hcorr_im :
        (Entry_6_3_10.correctionSeries (q : ℂ)).im = 0 :=
      correctionSeries_im_ofReal q hq

    have hre'' := hre'
    simp only [Complex.div_re] at hre''
    rw [hpsi_im2, hD_im2] at hre''
    simp only [mul_zero, sub_zero, zero_mul, add_zero] at hre''

    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.div_re]
    rw [hq_im, hD_im2, hcorr_im, hpsi_im2]
    simp only [mul_zero, sub_zero, zero_mul, add_zero]
    simpa [div_eq_mul_inv, mul_assoc] using hre''
  · -- Imaginary coordinate
    have hq_im : ((q : ℂ)).im = 0 := Complex.ofReal_im q
    have hD_im :
        (qPochhammerInfinity ((q : ℂ)^8) ((q : ℂ)^8)).im = 0 := by
      convert qPochhammerInfinity_im_ofReal (q^8) (q^8) hq8R using 1 <;> (try rfl)
      · simp [Complex.ofReal_pow]

    simp only [Complex.add_im, Complex.mul_im, Complex.div_im]
    rw [leftSeries_im_ofReal q hq,
        partialThetaSeries_im_ofReal q hq,
        correctionSeries_im_ofReal q hq,
        psi_im_ofReal q hq,
        hq_im,
        hD_im]
    simp

/-- The diagonal Euler product `z ↦ (z^8; z^8)_∞` is differentiable
throughout the open unit disk. -/
private theorem differentiableAt_qPoch8 (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (fun w : ℂ => qPochhammerInfinity (w^8) (w^8)) z := by
  -- Work on a slightly smaller closed-radius ball around 0 containing z.
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hzr : ‖z‖ < r := by
    rw [hr_def]
    linarith
  have hr0 : 0 < r := by
    rw [hr_def]
    linarith [norm_nonneg z]
  have hr1 : r < 1 := by
    rw [hr_def]
    linarith [hz]

  let s : Set ℂ := Metric.ball 0 r

  -- Geometric majorant for the perturbations
  --   -(w^8 * (w^8)^n).
  have hr8_nonneg : 0 ≤ r ^ 8 := by positivity
  have hr8_lt_one : r ^ 8 < 1 :=
    pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hgeom0 : Summable (fun n : ℕ => (r ^ 8) ^ n) :=
    summable_geometric_of_lt_one hr8_nonneg hr8_lt_one
  have hgeom : Summable (fun n : ℕ => (r ^ 8) ^ (n + 1)) := by
    have h := hgeom0.mul_left (r ^ 8)
    simpa [pow_succ, mul_comm] using h

  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ∀ w ∈ s,
          ‖-(w^8 * (w^8)^n)‖ ≤ (r^8)^(n+1) := by
    filter_upwards with n
    intro w hw
    have hwr : ‖w‖ ≤ r := by
      have hlt : ‖w‖ < r := by
        simpa [s, Metric.mem_ball, dist_zero_right] using hw
      exact hlt.le
    simp only [norm_neg, norm_mul, norm_pow]
    calc
      ‖w‖ ^ 8 * (‖w‖ ^ 8) ^ n
          ≤ r ^ 8 * (r ^ 8) ^ n := by
            gcongr
      _ = (r ^ 8) ^ (n + 1) := by
            rw [pow_succ]
            ring

  have htend :
      MultipliableLocallyUniformlyOn
        (fun n : ℕ => fun w : ℂ =>
          qPochhammerFactor (w^8) (w^8) n)
        s := by
    have hprod := Summable.multipliableLocallyUniformlyOn_nat_one_add
      (f := fun n : ℕ => fun w : ℂ => -(w^8 * (w^8)^n))
      Metric.isOpen_ball
      hgeom hbound
      (fun n => by fun_prop)
    simpa [qPochhammerFactor, sub_eq_add_neg] using hprod

  -- Every finite partial product is holomorphic.
  have hpartial :
      ∀ᶠ t : Finset ℕ in atTop,
        DifferentiableOn ℂ
          (fun w : ℂ =>
            ∏ n ∈ t, qPochhammerFactor (w^8) (w^8) n)
          s := by
    filter_upwards with t
    exact DifferentiableOn.fun_finset_prod
      (fun n _ => by
        unfold qPochhammerFactor
        apply DifferentiableOn.sub
        · exact differentiableOn_const (1 : ℂ)
        · apply DifferentiableOn.mul
          · exact differentiableOn_pow 8
          · exact (differentiableOn_pow 8).pow n)

  have hdiffOn :
      DifferentiableOn ℂ
        (fun w : ℂ => qPochhammerInfinity (w^8) (w^8)) s := by
    change DifferentiableOn ℂ
      (fun w : ℂ =>
        ∏' n : ℕ, qPochhammerFactor (w^8) (w^8) n) s
    exact htend.hasProdLocallyUniformlyOn.differentiableOn hpartial
      Metric.isOpen_ball

  have hzmem : z ∈ s := by
    simpa [s, Metric.mem_ball, dist_zero_right] using hzr
  have hsOpen : IsOpen s := by
    simpa [s] using Metric.isOpen_ball
  exact hdiffOn.differentiableAt (hsOpen.mem_nhds hzmem)

/-- Entry 6.3.10 holds for all complex `q` with `‖q‖ < 1` by analytic continuation
from the real axis via the identity theorem.
-/theorem literalStatement
    (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_10.literalStatement q := by
  -- Use the identity theorem: if two analytic functions agree on a set with
  -- an accumulation point in their domain, they agree everywhere.
  -- The domain is the unit disk, which is preconnected.
  -- The real interval (-1, 1) is a subset with accumulation point 0.
  -- We've already proved equality on the real axis (excluding 0) via
  -- literalStatement_of_real_nonzero.
  let f : ℂ → ℂ := Entry_6_3_10.leftSeries
  let g : ℂ → ℂ := fun q =>
    Entry_6_3_10.partialThetaSeries q +
      (q * Entry_6_3_10.psi q / qPochhammerInfinity (q^8) (q^8)) *
        Entry_6_3_10.correctionSeries q
  let U : Set ℂ := Metric.ball 0 1
  -- Show that f and g are analytic on U
  -- For complex functions, AnalyticOnNhd is equivalent to DifferentiableOn on open sets.
  have hf : AnalyticOnNhd ℂ f U := by
    -- leftSeries is differentiable on the unit disk (hasDerivAt_leftSeries)
    -- Use DifferentiableOn.analyticOnNhd to convert differentiability to analyticity.
    apply DifferentiableOn.analyticOnNhd
    · intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact (Entry_6_3_10.hasDerivAt_leftSeries z hz).differentiableAt.differentiableWithinAt
    · exact Metric.isOpen_ball
  have hg : AnalyticOnNhd ℂ g U := by
    -- The RHS is a combination of analytic functions:
    -- - partialThetaSeries is analytic (hasDerivAt_partialThetaSeries)
    -- - psi is analytic (hasDerivAt_psi)
    -- - correctionSeries is analytic (hasDerivAt_correctionSeries)
    -- - qPochhammerInfinity (q^8) (q^8) is analytic and nonzero (differentiableAt_qPoch8)
    apply DifferentiableOn.analyticOnNhd
    · intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      -- Show that g is differentiable at z
      -- g(z) = partialThetaSeries z + (z * psi z / qPoch8 z) * correctionSeries z
      -- Each component is differentiable, and the denominator is nonzero.
      have hz8 : ‖z^8‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
      have hqPoch8_ne_zero : qPochhammerInfinity (z^8) (z^8) ≠ 0 :=
        qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hz8 hz8
      -- partialThetaSeries is differentiable
      have h1 : DifferentiableAt ℂ Entry_6_3_10.partialThetaSeries z :=
        Entry_6_3_10.hasDerivAt_partialThetaSeries z hz |>.differentiableAt
      -- psi is differentiable
      have h2 : DifferentiableAt ℂ Entry_6_3_10.psi z :=
        Entry_6_3_10.hasDerivAt_psi z hz |>.differentiableAt
      -- correctionSeries is differentiable
      have h3 : DifferentiableAt ℂ Entry_6_3_10.correctionSeries z :=
        Entry_6_3_10.hasDerivAt_correctionSeries z hz |>.differentiableAt
      -- qPochhammerInfinity (q^8) (q^8) is differentiable
      have h5 : DifferentiableAt ℂ (fun w : ℂ => qPochhammerInfinity (w^8) (w^8)) z :=
        differentiableAt_qPoch8 z hz
      -- The identity function is differentiable
      have h6 : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
      -- Combine using arithmetic operations
      have h7 : DifferentiableAt ℂ (fun w : ℂ => w * Entry_6_3_10.psi w) z :=
        h6.mul h2
      have h8 : DifferentiableAt ℂ (fun w : ℂ => w * Entry_6_3_10.psi w / qPochhammerInfinity (w^8) (w^8)) z :=
        h7.div h5 hqPoch8_ne_zero
      have h9 : DifferentiableAt ℂ (fun w : ℂ => (w * Entry_6_3_10.psi w / qPochhammerInfinity (w^8) (w^8)) * Entry_6_3_10.correctionSeries w) z :=
        h8.mul h3
      exact (h1.add h9).differentiableWithinAt
    · exact Metric.isOpen_ball
  -- The unit disk is preconnected
  have hU : IsPreconnected U := by
    simpa [U] using Metric.isPreconnected_ball
  -- 0 is in the unit disk
  have h0 : (0 : ℂ) ∈ U := by
    dsimp [U]
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  -- f and g agree frequently near 0 (on the real axis)
  have hfg : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    -- Use the fact that the real interval (-1, 1) \ {0} accumulates at 0.
    -- We show that 0 is in the closure of the set of real points where f = g.
    have h : (0 : ℂ) ∈ closure {z : ℂ | z ≠ 0 ∧ f z = g z} := by
      -- Show that every neighborhood of 0 contains a real point where f = g.
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (ε / 2) (1 / 2)
      have hr0 : 0 < r := by
        dsimp [r]
        positivity
      have hrε : r < ε := by
        dsimp [r]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hr1 : r < 1 := by
        dsimp [r]
        exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨(r : ℂ), ?_, ?_⟩
      · constructor
        · intro h
          have : (r : ℝ) = 0 := by
            simp_all [Complex.ext_iff]
          linarith
        · exact literalStatement_of_real_nonzero r (ne_of_gt hr0) (by
            simpa [Complex.norm_real, abs_of_pos hr0] using hr1)
      · simpa [Complex.dist_eq, Complex.norm_real, abs_of_pos hr0] using hrε
    -- Convert the closure statement to a frequently statement.
    -- The set {z | z ≠ 0 ∧ f z = g z} is equal to {z | f z = g z} \ {0}.
    have h' : {z : ℂ | z ≠ 0 ∧ f z = g z} = {z : ℂ | f z = g z} \ {0} := by
      ext z
      simp [Set.mem_diff, Set.mem_singleton_iff]
      tauto
    rw [h'] at h
    rw [mem_closure_ne_iff_frequently_within] at h
    simpa [Set.mem_setOf_eq] using h
  -- Apply the identity theorem
  have heq : ∀ x ∈ U, f x = g x :=
    hf.eqOn_of_preconnected_of_frequently_eq hg hU h0 hfg
  -- Conclude that f q = g q for q ∈ U
  have hqmem : q ∈ U := by
    simpa [U, Metric.mem_ball, dist_zero_right] using hq
  unfold Entry_6_3_10.literalStatement f g at *
  simpa using heq q hqmem

end RNotes.PartII.Chapter06.Entry_6_3_10_Proof


