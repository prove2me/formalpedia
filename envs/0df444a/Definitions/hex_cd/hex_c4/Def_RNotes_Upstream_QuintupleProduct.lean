-- Prove2me | Definitions.hex_cd.hex_c4.Def_RNotes_Upstream_QuintupleProduct
-- name    : RNotes_Upstream_QuintupleProduct
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:41.629111+00:00
-- url     : https://prove2.me/theorems/cdc4123b-fdc5-5e67-9c9e-a1694e25b7e1
-- title:
--   Lost Notebook formalization support module Upstream.QuintupleProduct
-- statement:
--   Support module `RNotes.Upstream.QuintupleProduct` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.QuintupleProduct of the rnote repository at 70aab5fc.

import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited quintuple-product facade

The pinned q-series dependency proves Chan's Eq. (2.12) form.  This facade
first transports it to Chan's Theorem 4.4 form; downstream source files only
see the latter interface.
-/

namespace RNotes.Upstream

noncomputable abbrev quintupleTheoremProduct (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch04.theorem44ProductLHS q z

noncomputable abbrev quintupleTheoremSeries (q z : ℂ) : ℂ :=
  RNotesQseries.PartI.Ch04.theorem44SeriesRHS q z

noncomputable abbrev quintupleTheoremSeriesTerm (q z : ℂ) (n : ℤ) : ℂ :=
  RNotesQseries.PartI.Ch04.theorem44SeriesTerm q z n

/-- The natural-number exponent in the series side of Chan's Theorem 4.4. -/
abbrev quintupleTheoremSeriesExponentIndex (n : ℤ) : ℕ :=
  RNotesQseries.PartI.Ch04.theorem44SeriesExponentIndex n

/--
The natural exponent used upstream is the nonnegative integer
`n(3n+1)/2`.
-/
theorem quintupleTheoremSeriesExponentIndex_cast (n : ℤ) :
    ((quintupleTheoremSeriesExponentIndex n : ℕ) : ℤ) =
      n * (3 * n + 1) / 2 := by
  apply Int.toNat_of_nonneg
  apply Int.ediv_nonneg _ (by norm_num)
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Facade-level formula for one term of Chan's Theorem 4.4 series. -/
theorem quintupleTheoremSeriesTerm_formula (q z : ℂ) (n : ℤ) :
    quintupleTheoremSeriesTerm q z n =
      q ^ quintupleTheoremSeriesExponentIndex n *
        (z ^ (3 * n) - z ^ (-(3 * n) - 1)) :=
  rfl

/-- Facade-level expansion of Chan's Theorem 4.4 bilateral series. -/
theorem quintupleTheoremSeries_eq_tsum (q z : ℂ) :
    quintupleTheoremSeries q z =
      ∑' n : ℤ, quintupleTheoremSeriesTerm q z n :=
  rfl

/--
Chan's five product factors are the corresponding analytic q-Pochhammer
products.  The norm hypothesis supplies the multiplicativity of `tprod`.
-/
theorem quintupleTheoremProduct_eq_qPochhammer
    (q z : ℂ) (hq : ‖q‖ < 1) :
    quintupleTheoremProduct q z =
      RNotes.qPochhammerInfinity q q *
        RNotes.qPochhammerInfinity (z * q) q *
        RNotes.qPochhammerInfinity z⁻¹ q *
        RNotes.qPochhammerInfinity (z ^ 2 * q) (q ^ 2) *
        RNotes.qPochhammerInfinity (z⁻¹ ^ 2 * q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h0 : Multipliable (RNotes.qPochhammerFactor q q) :=
    (RNotes.qPochhammer_converges q q hq).multipliable
  have h1 : Multipliable (RNotes.qPochhammerFactor (z * q) q) :=
    (RNotes.qPochhammer_converges (z * q) q hq).multipliable
  have h2 : Multipliable (RNotes.qPochhammerFactor z⁻¹ q) :=
    (RNotes.qPochhammer_converges z⁻¹ q hq).multipliable
  have h3 :
      Multipliable (RNotes.qPochhammerFactor (z ^ 2 * q) (q ^ 2)) :=
    (RNotes.qPochhammer_converges (z ^ 2 * q) (q ^ 2) hq2).multipliable
  have h4 :
      Multipliable (RNotes.qPochhammerFactor (z⁻¹ ^ 2 * q) (q ^ 2)) :=
    (RNotes.qPochhammer_converges (z⁻¹ ^ 2 * q) (q ^ 2) hq2).multipliable
  unfold quintupleTheoremProduct
    RNotesQseries.PartI.Ch04.theorem44ProductLHS
  simp only [RNotes.qPochhammerInfinity]
  calc
    (∏' n : ℕ,
        RNotesQseries.PartI.Ch04.theorem44ProductFactor q z n) =
        ∏' n : ℕ,
          ((((RNotes.qPochhammerFactor q q n *
              RNotes.qPochhammerFactor (z * q) q n) *
            RNotes.qPochhammerFactor z⁻¹ q n) *
            RNotes.qPochhammerFactor (z ^ 2 * q) (q ^ 2) n) *
            RNotes.qPochhammerFactor (z⁻¹ ^ 2 * q) (q ^ 2) n) := by
      apply tprod_congr
      intro n
      simp [RNotesQseries.PartI.Ch04.theorem44ProductFactor,
        RNotes.qPochhammerFactor, pow_succ, pow_mul]
      ring
    _ = (∏' n : ℕ, RNotes.qPochhammerFactor q q n) *
          (∏' n : ℕ, RNotes.qPochhammerFactor (z * q) q n) *
          (∏' n : ℕ, RNotes.qPochhammerFactor z⁻¹ q n) *
          (∏' n : ℕ,
            RNotes.qPochhammerFactor (z ^ 2 * q) (q ^ 2) n) *
          (∏' n : ℕ,
            RNotes.qPochhammerFactor (z⁻¹ ^ 2 * q) (q ^ 2) n) := by
      rw [(((h0.mul h1).mul h2).mul h3).tprod_mul h4,
        ((h0.mul h1).mul h2).tprod_mul h3,
        (h0.mul h1).tprod_mul h2, h0.tprod_mul h1]

/--
Chan's Theorem 4.4 form of the quintuple product identity.

The upstream final theorem is stated after `q ↦ q²`.  Algebraic closure
provides a square root internally; the conclusion is independent of that
choice.
-/
theorem quintupleTheorem_identity
    (q z : ℂ) (hqnorm : ‖q‖ < 1) (hq : q ≠ 0) (hz : z ≠ 0) :
    quintupleTheoremProduct q z = quintupleTheoremSeries q z := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro hzero
    apply hq
    simpa [hzero] using hr.symm
  have hrnorm : ‖r‖ < 1 := by
    have hsq : ‖r‖ ^ 2 < 1 := by
      rw [← norm_pow, hr]
      exact hqnorm
    have habs : |‖r‖| < 1 := (sq_lt_one_iff_abs_lt_one ‖r‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg r)] using habs
  let s : ℂ := z * r
  have hs : s ≠ 0 := mul_ne_zero hz hr0
  have hsdiv : s / r = z := by
    dsimp [s]
    field_simp
  have hquintuple :=
    RNotesQseries.PartI.Ch04.quintupleProduct_identity
      r s hrnorm hr0 hs
  have htransport :=
    RNotesQseries.PartI.Ch04.theorem44_substitution_identity_of_quintupleProduct
      r s hr0 hs hquintuple
  rw [hr, hsdiv] at htransport
  exact htransport

end RNotes.Upstream


