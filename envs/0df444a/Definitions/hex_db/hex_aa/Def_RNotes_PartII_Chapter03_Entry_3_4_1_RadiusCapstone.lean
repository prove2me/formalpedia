-- Prove2me | Definitions.hex_db.hex_aa.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusCapstone
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_RadiusCapstone
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:55:27.562+00:00
-- url     : https://prove2.me/theorems/dbaa9868-34ea-5e7e-9828-8d3cdc323f77
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_RadiusCapstone
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_RadiusCapstone` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_RadiusCapstone of the rnote repository at 10f18208.

import Definitions.hex_42.hex_76.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusSums

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: the generic Bailey--Watson capstone

All finite algebra and analytic interchange now meet in one limit argument.
For every radius, the normalized terminating Watson identity equates the
finite left block with the finite Bailey prefactor times the finite right
block.  The three independently proved limits identify these quantities
with the two unilateral source series, `(1+a)` times Bailey's product
prefactor, and the paired theta series divided by `(1+a)`.  The two endpoint
factors cancel, yielding the bilateral Bailey transformation and hence the
printed identity on the generic locus `a ≠ 1`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open Filter
open scoped Topology

/-! ## Limit of the normalized finite Watson identity -/

/-- Passing the fixed-radius normalized Watson identity to `N→∞` proves
the exact Bailey-limit brick.  The proof deliberately keeps the factors
`1+a` and `1/(1+a)` visible until the final scalar cancellation, so the
normalization cannot be lost in series notation. -/
theorem baileyLimitStatement_of_finiteWatson
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (ha1 : a ≠ 1) (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    baileyLimitStatement a q := by
  have hpref := tendsto_finiteBaileyPrefactorCore_zero hsource hbailey
  have hright := tendsto_finiteRightDeformationSum_zero
    hsource hq hden hbailey
  have hleft := tendsto_finiteLeftDeformationSum_zero hsource hq hden
  have hfinite : ∀ N : ℕ,
      finiteBaileyPrefactorCore a q 0 N *
          finiteRightDeformationSum a q 0 N =
        finiteLeftDeformationSum a q 0 N :=
    finiteWatsonDeformationNormalized_zero_of_admissible
      hsource hq ha1 hden hbailey
  have hproductAsLeft : Tendsto
      (fun N : ℕ => finiteLeftDeformationSum a q 0 N)
      atTop
      (nhds (((1 + a) * baileyPrefactor a q) *
        (baileyThetaSeries a q / (1 + a)))) := by
    exact (hpref.mul hright).congr'
      (Eventually.of_forall fun N => hfinite N)
  have hlimit :
      ((1 + a) * baileyPrefactor a q) *
          (baileyThetaSeries a q / (1 + a)) =
        firstSeries a q + secondSeries a q :=
    tendsto_nhds_unique hproductAsLeft hleft
  have hcancel :
      ((1 + a) * baileyPrefactor a q) *
          (baileyThetaSeries a q / (1 + a)) =
        baileyPrefactor a q * baileyThetaSeries a q := by
    field_simp [hbailey.2.2.2.2.2.2.1]
  unfold baileyLimitStatement
  calc
    firstSeries a q + secondSeries a q =
        ((1 + a) * baileyPrefactor a q) *
          (baileyThetaSeries a q / (1 + a)) := hlimit.symm
    _ = baileyPrefactor a q * baileyThetaSeries a q := hcancel

/-- The bilateral formulation of Bailey's transformation follows by
reassembling the two unilateral source halves.  This is the missing generic
transformation brick, proved from the terminating Watson identity rather
than assumed as a premise. -/
theorem baileyTransformStatement_of_finiteWatson
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (ha1 : a ≠ 1) (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    baileyTransformStatement a q := by
  unfold baileyTransformStatement
  rw [baileyBilateralSeries_eq_sourceSeries hsource hq hden]
  exact baileyLimitStatement_of_finiteWatson
    hsource hq ha1 hden hbailey

/-- Entry 3.4.1 on the generic Watson locus.  Once the new Bailey brick has
been obtained, the final passage to the book's notation uses only the
already verified theta split and product normalization.  The restriction
`a≠1` belongs to this finite-Watson proof route; the printed special value is
kept as a separate removable-endpoint obligation. -/
theorem statement_of_finiteWatson
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (ha1 : a ≠ 1) (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    statement a q := by
  exact statement_of_baileyLimit hsource hq hden hbailey
    (baileyLimitStatement_of_finiteWatson
      hsource hq ha1 hden hbailey)

end RNotes.PartII.Chapter03.Entry_3_4_1


