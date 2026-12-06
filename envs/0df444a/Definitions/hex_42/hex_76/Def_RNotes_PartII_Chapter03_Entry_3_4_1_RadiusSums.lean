-- Prove2me | Definitions.hex_42.hex_76.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusSums
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_RadiusSums
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:54:27.521775+00:00
-- url     : https://prove2.me/theorems/4276c31f-c8d1-590e-817a-6af0becf1c4f
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_RadiusSums
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_RadiusSums` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_RadiusSums of the rnote repository at 10f18208.

import Definitions.hex_ee.hex_07.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusBounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: Tannery limits of the growing Cauchy blocks

The fixed-radius Bailey--Watson identity is a sum over the centered triangle
`-N ≤ k ≤ N`.  To pass to the bilateral limit, this module extends each of
its four half-blocks by zero to a sequence on `ℕ`.  The correction factors
converge pointwise to one, while the uniform triangle bounds from
`Entry_3_4_1_RadiusBounds` turn the absolutely summable endpoint sequences
into radius-independent majorants.  Tannery's theorem then supplies the
limit of each growing finite sum.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open Filter
open scoped Topology

/-! ## Zero extensions of the four triangular blocks -/

/-- The nonnegative left half of the radius-`N` Cauchy block, extended by
zero beyond `n=N`.  This converts a growing finite sum into a `tsum` over one
fixed index type, which is the form required by Tannery's theorem. -/
noncomputable def leftPositiveRadiusTerm
    (a q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    leftDeformationTerm a q 0 n *
      cauchyLeftPositiveCorrection a q 0 N n
  else 0

/-- The negative left half uses `m=r+1`, so its radius-`N` support is
`r<N`.  The endpoint deformation at `t=0` is exactly `secondTerm r`. -/
noncomputable def leftNegativeRadiusTerm
    (a q : ℂ) (N r : ℕ) : ℂ :=
  if r < N then
    leftNegativeDeformationTerm a q 0 (r + 1) *
      cauchyLeftNegativeCorrection a q 0 N (r + 1)
  else 0

/-- The nonnegative right half of the centered very-well-poised block,
extended by zero outside `n≤N`.  Its endpoint is the nonnegative half of
Bailey's paired theta summand divided by `1+a`. -/
noncomputable def rightPositiveRadiusTerm
    (a q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    rightDeformationTerm a q 0 n *
      cauchyRightPositiveCorrection a q N n
  else 0

/-- The negative right half uses the canonical `Int.negSucc r` coordinate,
represented in the finite deformation by the positive distance `r+1` from
the center. -/
noncomputable def rightNegativeRadiusTerm
    (a q : ℂ) (N r : ℕ) : ℂ :=
  if r < N then
    rightNegativeDeformationTerm a q 0 (r + 1) *
      cauchyRightNegativeCorrection a q N (r + 1)
  else 0

/-! ## The two left half-block limits -/

/-- At every fixed nonnegative index, the zero-extended positive left term
eventually enters the Cauchy triangle and its correction tends to one. -/
theorem tendsto_leftPositiveRadiusTerm
    (a q : ℂ) (hq : q ≠ 0) (hqnorm : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => leftPositiveRadiusTerm a q N n)
      atTop (nhds (firstTerm a q n)) := by
  have ht : Tendsto
      (fun N : ℕ => firstTerm a q n *
        cauchyLeftPositiveCorrection a q 0 N n)
      atTop (nhds (firstTerm a q n * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyLeftPositiveCorrection_zero a q hq hqnorm n)
  have ht' : Tendsto
      (fun N : ℕ => firstTerm a q n *
        cauchyLeftPositiveCorrection a q 0 N n)
      atTop (nhds (firstTerm a q n)) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  simp [leftPositiveRadiusTerm, hN, leftDeformationTerm_zero]

/-- The uniform positive correction bound multiplies the absolutely
summable first endpoint series, giving a single majorant for all radii and
all indices. -/
theorem tendsto_leftPositiveRadiusSum
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        leftDeformationTerm a q 0 n *
          cauchyLeftPositiveCorrection a q 0 N n)
      atTop (nhds (firstSeries a q)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyLeftPositiveCorrection_zero_norm_bound
      a q hq hsource.1
  have hsum := firstTerm_summable hsource hden
  have hbound : Summable (fun n : ℕ => C * ‖firstTerm a q n‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖leftPositiveRadiusTerm a q N n‖ ≤ C * ‖firstTerm a q n‖ :=
    Eventually.of_forall fun N n => by
      by_cases hn : n ≤ N
      · rw [leftPositiveRadiusTerm, if_pos hn,
          leftDeformationTerm_zero, norm_mul]
        calc
          ‖firstTerm a q n‖ *
                ‖cauchyLeftPositiveCorrection a q 0 N n‖ ≤
              ‖firstTerm a q n‖ * C :=
            mul_le_mul_of_nonneg_left (hC N n hn) (norm_nonneg _)
          _ = C * ‖firstTerm a q n‖ := mul_comm _ _
      · rw [leftPositiveRadiusTerm, if_neg hn, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_leftPositiveRadiusTerm a q hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' n : ℕ, leftPositiveRadiusTerm a q N n) =
        ∑ n ∈ Finset.range (N + 1),
          leftDeformationTerm a q 0 n *
            cauchyLeftPositiveCorrection a q 0 N n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [leftPositiveRadiusTerm, if_pos]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    · intro n hn
      rw [leftPositiveRadiusTerm, if_neg]
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
  unfold firstSeries
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- At a fixed negative coordinate `r`, the radius is eventually larger
than `r`; the reflected correction then tends to one and leaves the second
unilateral endpoint term. -/
theorem tendsto_leftNegativeRadiusTerm
    (a q : ℂ) (hq : q ≠ 0) (hqnorm : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ => leftNegativeRadiusTerm a q N r)
      atTop (nhds (secondTerm a q r)) := by
  have ht : Tendsto
      (fun N : ℕ => secondTerm a q r *
        cauchyLeftNegativeCorrection a q 0 N (r + 1))
      atTop (nhds (secondTerm a q r * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyLeftNegativeCorrection_zero
        a q hq hqnorm (r + 1))
  have ht' : Tendsto
      (fun N : ℕ => secondTerm a q r *
        cauchyLeftNegativeCorrection a q 0 N (r + 1))
      atTop (nhds (secondTerm a q r)) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop r] with N hN
  simp [leftNegativeRadiusTerm, hN,
    leftNegativeDeformationTerm_zero_eq_secondTerm]

/-- Tannery's theorem on the reflected half uses the same triangle-uniform
correction estimate and the absolute summability of `secondTerm`. -/
theorem tendsto_leftNegativeRadiusSum
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    Tendsto
      (fun N : ℕ => ∑ r ∈ Finset.range N,
        leftNegativeDeformationTerm a q 0 (r + 1) *
          cauchyLeftNegativeCorrection a q 0 N (r + 1))
      atTop (nhds (secondSeries a q)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyLeftNegativeCorrection_zero_norm_bound
      a q hq hsource.1
  have hsum := secondTerm_summable hsource hden
  have hbound : Summable (fun r : ℕ => C * ‖secondTerm a q r‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
      ‖leftNegativeRadiusTerm a q N r‖ ≤ C * ‖secondTerm a q r‖ :=
    Eventually.of_forall fun N r => by
      by_cases hr : r < N
      · have hm : r + 1 ≤ N := by omega
        rw [leftNegativeRadiusTerm, if_pos hr,
          leftNegativeDeformationTerm_zero_eq_secondTerm, norm_mul]
        calc
          ‖secondTerm a q r‖ *
                ‖cauchyLeftNegativeCorrection a q 0 N (r + 1)‖ ≤
              ‖secondTerm a q r‖ * C :=
            mul_le_mul_of_nonneg_left (hC N (r + 1) hm) (norm_nonneg _)
          _ = C * ‖secondTerm a q r‖ := mul_comm _ _
      · rw [leftNegativeRadiusTerm, if_neg hr, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_leftNegativeRadiusTerm a q hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' r : ℕ, leftNegativeRadiusTerm a q N r) =
        ∑ r ∈ Finset.range N,
          leftNegativeDeformationTerm a q 0 (r + 1) *
            cauchyLeftNegativeCorrection a q 0 N (r + 1) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [leftNegativeRadiusTerm, if_pos (Finset.mem_range.mp hr)]
    · intro r hr
      rw [leftNegativeRadiusTerm, if_neg]
      simpa [Finset.mem_range] using hr
  unfold secondSeries
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- The complete left finite deformation converges to the sum of the two
unilateral source series.  This is the left analytic half of the
fixed-radius Bailey--Watson limit. -/
theorem tendsto_finiteLeftDeformationSum_zero
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q) :
    Tendsto (fun N : ℕ => finiteLeftDeformationSum a q 0 N)
      atTop (nhds (firstSeries a q + secondSeries a q)) := by
  simpa [finiteLeftDeformationSum] using
    (tendsto_leftPositiveRadiusSum hsource hq hden).add
      (tendsto_leftNegativeRadiusSum hsource hq hden)

/-! ## Summability and limits of the two right half-blocks -/

/-- Bailey admissibility supplies every finite endpoint denominator on both
right halves.  The shifted family `(-1/a;Q)_m` is recovered by adjoining its
initial factor to the admitted `(-Q/a;Q)_∞` tail; this is exactly the
endpoint-regularity argument already used at fixed radius. -/
theorem rightEndpointDenominators_of_admissible
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    (∀ n : ℕ, Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0) ∧
      ∀ m : ℕ, Upstream.finiteQPoch (-1 / a) (q ^ 2) m ≠ 0 := by
  constructor
  · intro n
    exact (finiteHomogeneousEndpointRegular_of_admissible
      hsource hq hden hbailey n).rightPositiveCoreDen n le_rfl
  · intro m
    cases m with
    | zero => simp [Upstream.finiteQPoch]
    | succ r =>
        exact (finiteHomogeneousEndpointRegular_of_admissible
          hsource hq hden hbailey (r + 1)).rightNegativeCoreDen
            (r + 1) (by omega) le_rfl

/-- The paired theta summand is absolutely summable on the full integer
lattice.  This packages the two Ramanujan theta components into the exact
summand produced by Bailey's endpoint. -/
theorem baileyThetaTerm_summable {a q : ℂ}
    (hsource : sourceDomain a q) :
    Summable (baileyThetaTerm a q) := by
  obtain ⟨hfirst, hsecond⟩ := thetaComponentsSummable hsource
  unfold ThetaSummable at hfirst hsecond
  unfold baileyThetaTerm
  exact hfirst.add (hsecond.mul_left a)

/-- Absolute summability of the positive right endpoint follows by
identifying it with the nonnegative theta half divided by the nonzero global
factor `1+a`. -/
theorem rightDeformationTerm_zero_summable
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    Summable (fun n : ℕ => rightDeformationTerm a q 0 n) := by
  have hsplit :=
    (summable_int_iff_summable_nat_and_neg.mp
      (baileyThetaTerm_summable hsource)).1
  have hfinite :=
    (rightEndpointDenominators_of_admissible
      hsource hq hden hbailey).1
  exact (hsplit.div_const (1 + a)).congr fun n =>
    (rightDeformationTerm_zero_eq_baileyThetaTerm_natCast
      a q hsource.2 hbailey.2.2.2.2.2.2.1 hfinite n).symm

/-- The strictly negative endpoint is the shifted negative natural half of
the same bilateral theta series.  Removing the duplicated zero coordinate
via `summable_nat_add_iff` gives precisely the `Int.negSucc` tail. -/
theorem rightNegativeDeformationTerm_zero_summable
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    Summable
      (fun r : ℕ => rightNegativeDeformationTerm a q 0 (r + 1)) := by
  have hsplit :=
    (summable_int_iff_summable_nat_and_neg.mp
      (baileyThetaTerm_summable hsource)).2
  have hnegative : Summable
      (fun r : ℕ => baileyThetaTerm a q (Int.negSucc r)) := by
    first | exact (summable_nat_add_iff 1).2 hsplit | (have hsimpa_aux := (summable_nat_add_iff 1).2 hsplit; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (summable_nat_add_iff 1).2 hsplit; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hsplit) | simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hsplit
  have hfinite :=
    (rightEndpointDenominators_of_admissible
      hsource hq hden hbailey).2
  exact (hnegative.div_const (1 + a)).congr fun r =>
    (rightNegativeDeformationTerm_zero_eq_baileyThetaTerm_negSucc
      a q hsource.2 hbailey.2.2.2.2.2.2.1 hfinite r).symm

/-- At fixed nonnegative index, the positive right zero extension
eventually lies inside the triangle and its correction tends to one. -/
theorem tendsto_rightPositiveRadiusTerm
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqnorm : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => rightPositiveRadiusTerm a q N n)
      atTop (nhds (rightDeformationTerm a q 0 n)) := by
  have ht : Tendsto
      (fun N : ℕ => rightDeformationTerm a q 0 n *
        cauchyRightPositiveCorrection a q N n)
      atTop (nhds (rightDeformationTerm a q 0 n * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyRightPositiveCorrection a q ha hq hqnorm n)
  have ht' : Tendsto
      (fun N : ℕ => rightDeformationTerm a q 0 n *
        cauchyRightPositiveCorrection a q N n)
      atTop (nhds (rightDeformationTerm a q 0 n)) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  simp [rightPositiveRadiusTerm, hN]

/-- The positive right block satisfies Tannery's hypotheses with the
absolutely summable endpoint deformation as majorant. -/
theorem tendsto_rightPositiveRadiusSum
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        rightDeformationTerm a q 0 n *
          cauchyRightPositiveCorrection a q N n)
      atTop (nhds (∑' n : ℕ, rightDeformationTerm a q 0 n)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyRightPositiveCorrection_norm_bound
      a q hq hsource.1 hbailey
  have hsum := rightDeformationTerm_zero_summable
    hsource hq hden hbailey
  have hbound : Summable
      (fun n : ℕ => C * ‖rightDeformationTerm a q 0 n‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖rightPositiveRadiusTerm a q N n‖ ≤
        C * ‖rightDeformationTerm a q 0 n‖ :=
    Eventually.of_forall fun N n => by
      by_cases hn : n ≤ N
      · rw [rightPositiveRadiusTerm, if_pos hn, norm_mul]
        calc
          ‖rightDeformationTerm a q 0 n‖ *
                ‖cauchyRightPositiveCorrection a q N n‖ ≤
              ‖rightDeformationTerm a q 0 n‖ * C :=
            mul_le_mul_of_nonneg_left (hC N n hn) (norm_nonneg _)
          _ = C * ‖rightDeformationTerm a q 0 n‖ := mul_comm _ _
      · rw [rightPositiveRadiusTerm, if_neg hn, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_rightPositiveRadiusTerm a q hsource.2 hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' n : ℕ, rightPositiveRadiusTerm a q N n) =
        ∑ n ∈ Finset.range (N + 1),
          rightDeformationTerm a q 0 n *
            cauchyRightPositiveCorrection a q N n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [rightPositiveRadiusTerm, if_pos]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    · intro n hn
      rw [rightPositiveRadiusTerm, if_neg]
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- The reflected right zero extension converges pointwise to the negative
endpoint deformation at `Int.negSucc r`. -/
theorem tendsto_rightNegativeRadiusTerm
    (a q : ℂ) (hq : q ≠ 0) (hqnorm : ‖q‖ < 1) (r : ℕ) :
    Tendsto (fun N : ℕ => rightNegativeRadiusTerm a q N r)
      atTop (nhds (rightNegativeDeformationTerm a q 0 (r + 1))) := by
  have ht : Tendsto
      (fun N : ℕ => rightNegativeDeformationTerm a q 0 (r + 1) *
        cauchyRightNegativeCorrection a q N (r + 1))
      atTop (nhds (rightNegativeDeformationTerm a q 0 (r + 1) * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyRightNegativeCorrection a q hq hqnorm (r + 1))
  have ht' : Tendsto
      (fun N : ℕ => rightNegativeDeformationTerm a q 0 (r + 1) *
        cauchyRightNegativeCorrection a q N (r + 1))
      atTop (nhds (rightNegativeDeformationTerm a q 0 (r + 1))) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop r] with N hN
  simp [rightNegativeRadiusTerm, hN]

/-- Tannery's theorem on the reflected right half uses the companion
uniform correction bound and the shifted negative theta summability. -/
theorem tendsto_rightNegativeRadiusSum
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    Tendsto
      (fun N : ℕ => ∑ r ∈ Finset.range N,
        rightNegativeDeformationTerm a q 0 (r + 1) *
          cauchyRightNegativeCorrection a q N (r + 1))
      atTop
        (nhds (∑' r : ℕ,
          rightNegativeDeformationTerm a q 0 (r + 1))) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyRightNegativeCorrection_norm_bound
      a q hq hsource.1 hbailey
  have hsum := rightNegativeDeformationTerm_zero_summable
    hsource hq hden hbailey
  have hbound : Summable
      (fun r : ℕ => C *
        ‖rightNegativeDeformationTerm a q 0 (r + 1)‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ r : ℕ,
      ‖rightNegativeRadiusTerm a q N r‖ ≤
        C * ‖rightNegativeDeformationTerm a q 0 (r + 1)‖ :=
    Eventually.of_forall fun N r => by
      by_cases hr : r < N
      · have hm : r + 1 ≤ N := by omega
        rw [rightNegativeRadiusTerm, if_pos hr, norm_mul]
        calc
          ‖rightNegativeDeformationTerm a q 0 (r + 1)‖ *
                ‖cauchyRightNegativeCorrection a q N (r + 1)‖ ≤
              ‖rightNegativeDeformationTerm a q 0 (r + 1)‖ * C :=
            mul_le_mul_of_nonneg_left (hC N (r + 1) hm) (norm_nonneg _)
          _ = C * ‖rightNegativeDeformationTerm a q 0 (r + 1)‖ :=
            mul_comm _ _
      · rw [rightNegativeRadiusTerm, if_neg hr, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_rightNegativeRadiusTerm a q hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' r : ℕ, rightNegativeRadiusTerm a q N r) =
        ∑ r ∈ Finset.range N,
          rightNegativeDeformationTerm a q 0 (r + 1) *
            cauchyRightNegativeCorrection a q N (r + 1) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [rightNegativeRadiusTerm, if_pos (Finset.mem_range.mp hr)]
    · intro r hr
      rw [rightNegativeRadiusTerm, if_neg]
      simpa [Finset.mem_range] using hr
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- The two natural endpoint halves reassemble Bailey's bilateral theta
series.  Division by the common nonzero factor `1+a` can be carried outside
both absolutely convergent sums. -/
theorem rightEndpointTsums_eq_baileyThetaSeries_div
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    (∑' n : ℕ, rightDeformationTerm a q 0 n) +
        (∑' r : ℕ, rightNegativeDeformationTerm a q 0 (r + 1)) =
      baileyThetaSeries a q / (1 + a) := by
  have htheta := baileyThetaTerm_summable hsource
  have hpositive :=
    (summable_int_iff_summable_nat_and_neg.mp htheta).1
  have hnegative : Summable
      (fun r : ℕ => baileyThetaTerm a q (Int.negSucc r)) := by
    have hneg := (summable_int_iff_summable_nat_and_neg.mp htheta).2
    first | exact (summable_nat_add_iff 1).2 hneg | (have hsimpa_aux := (summable_nat_add_iff 1).2 hneg; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (summable_nat_add_iff 1).2 hneg; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hneg) | simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hneg
  have hfinite := rightEndpointDenominators_of_admissible
    hsource hq hden hbailey
  rw [show (∑' n : ℕ, rightDeformationTerm a q 0 n) =
      (∑' n : ℕ, baileyThetaTerm a q (n : ℤ) / (1 + a)) by
        apply tsum_congr
        exact rightDeformationTerm_zero_eq_baileyThetaTerm_natCast
          a q hsource.2 hbailey.2.2.2.2.2.2.1 hfinite.1,
    show (∑' r : ℕ, rightNegativeDeformationTerm a q 0 (r + 1)) =
      (∑' r : ℕ,
        baileyThetaTerm a q (Int.negSucc r) / (1 + a)) by
        apply tsum_congr
        exact rightNegativeDeformationTerm_zero_eq_baileyThetaTerm_negSucc
          a q hsource.2 hbailey.2.2.2.2.2.2.1 hfinite.2,
    tsum_div_const, tsum_div_const, ← add_div]
  congr 1
  unfold baileyThetaSeries
  exact (tsum_of_nat_of_neg_add_one hpositive
    (by simpa only [Int.negSucc_eq] using hnegative)).symm

/-- The complete right finite deformation converges to Bailey's bilateral
theta series divided by its telescoping endpoint factor. -/
theorem tendsto_finiteRightDeformationSum_zero
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    Tendsto (fun N : ℕ => finiteRightDeformationSum a q 0 N)
      atTop (nhds (baileyThetaSeries a q / (1 + a))) := by
  have ht := (tendsto_rightPositiveRadiusSum hsource hq hden hbailey).add
    (tendsto_rightNegativeRadiusSum hsource hq hden hbailey)
  rw [← rightEndpointTsums_eq_baileyThetaSeries_div
    hsource hq hden hbailey]
  simpa [finiteRightDeformationSum] using ht

end RNotes.PartII.Chapter03.Entry_3_4_1


