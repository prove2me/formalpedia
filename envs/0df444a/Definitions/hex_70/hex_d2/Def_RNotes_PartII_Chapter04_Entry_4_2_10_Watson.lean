-- Prove2me | Definitions.hex_70.hex_d2.Def_RNotes_PartII_Chapter04_Entry_4_2_10_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_10_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:11:28.314456+00:00
-- url     : https://prove2.me/theorems/70d2feb9-e9f9-54b9-8048-2576c3403846
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_10_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_10_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_10_Watson of the rnote repository at 968ff9e5.

import Definitions.hex_ef.hex_68.Def_RNotes_PartII_Chapter04_Entry_4_2_7_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.10: finite Watson specialization

The `8phi7` side is invariant under exchanging `beta=-1` and `delta=q`, so
the finite theta kernel from Entry 4.2.7 can be reused.  Watson's transformed
`4phi3` side is not invariant under this exchange.  This file constructs only
that new homogeneous side and its finite endpoint.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_10.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-!
## Homogeneous transformed side

The source sends two Watson parameters to infinity.  Multiplying their
reciprocal Pochhammer factors by the compensating powers before setting the
scale `t` to zero retains the polynomial endpoint that the printed limiting
notation denotes.
-/

/-- The homogeneous `4phi3` summand for the Entry 4.2.10 specialization.
The two `scaledInverseParameterDeformation` factors regularize the reciprocal
parameters before their common scale tends to zero. -/
noncomputable def extendedFourTerm
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch (-1) Q k *
      scaledInverseParameterDeformation Q 1 t k *
      Upstream.finiteQPoch (a * q * t) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (a * q) Q k *
      Upstream.finiteQPoch (a * Q * t) Q k *
      scaledInverseParameterDeformation Q (-Q⁻¹ ^ N / a) t k) *
    Q ^ k

/-- The terminating transformed sum, truncated at the Watson index `N`. -/
noncomputable def extendedFourSum
    (q a t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm q a t N k

/-- Watson's finite product prefactor in homogeneous endpoint coordinates. -/
noncomputable def extendedPrefactor
    (q a t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (a * Q) Q N *
      Upstream.finiteQPoch (-a * Q * t) Q N /
    (Upstream.finiteQPoch (-a * Q) Q N *
      Upstream.finiteQPoch (a * Q * t) Q N)

/-- The complete denominator of the homogeneous transformed summand.  Naming
it isolates the ordinary-division condition needed for continuity at `t=0`. -/
noncomputable def extendedFourDenominator
    (q a t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPochhammer Q k *
    Upstream.finiteQPoch (a * q) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    scaledInverseParameterDeformation Q (-Q⁻¹ ^ N / a) t k

/-- The denominator of the homogeneous finite prefactor. -/
noncomputable def extendedPrefactorDenominator
    (q a t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (-a * Q) Q N *
    Upstream.finiteQPoch (a * Q * t) Q N

/-- Exchanging the symmetric Watson parameters `beta=-1` and `delta=q`
leaves the very-well-poised `8phi7` summand from Entry 4.2.7 unchanged. -/
theorem extendedEightTerm_eq_standard
    (q a t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0) :
    RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightTerm q a t N k =
      watsonStandardEightPhiTerm
        a (q ^ 2) q (1 / t) (-1) (1 / t) N k := by
  rw [RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightTerm_eq_standard q a t N k hq ht h1a]
  unfold watsonStandardEightPhiTerm
  ring

/-- The new homogeneous summand agrees with Watson's standard transformed
summand away from the reciprocal-parameter endpoint. -/
theorem extendedFourTerm_eq_standard
    (q a t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm q a t N k =
      watsonStandardFourPhiTerm
        a (q ^ 2) q (1 / t) (-1) (1 / t) N k := by
  let Q := q ^ 2
  have hswap :
      watsonStandardFourPhiTerm a Q q (1 / t) (-1) (1 / t) N k =
        watsonStandardFourPhiTerm a Q q (1 / t) (1 / t) (-1) N k := by
    unfold watsonStandardFourPhiTerm
    ring
  have hhom := watsonStandardFourPhiTerm_eq_homogeneous
    a Q q (1 / t) (-1) t N k ha ht
  have hc : a * Q / (1 / t) = a * Q * t := by
    field_simp [ht]
  have hbc : a * Q / (q * (1 / t)) = a * q * t := by
    dsimp [Q]
    field_simp [hq, ht]
  have hqdiv : a * Q / q = a * q := by
    dsimp [Q]
    field_simp [hq]
  rw [hswap, hhom]
  unfold extendedFourTerm watsonHomogeneousFourPhiTerm
  dsimp [Q]
  rw [hc, hbc, hqdiv]
  dsimp [Q]
  ring_nf

/-- The homogeneous prefactor agrees with Watson's standard prefactor for
nonzero scale. -/
theorem extendedPrefactor_eq_standard
    (q a t : ℂ) (N : ℕ) (ht : t ≠ 0) :
    extendedPrefactor q a t N =
      watsonStandardPrefactor a (q ^ 2) (-1) (1 / t) N := by
  let Q := q ^ 2
  have hswap :
      watsonStandardPrefactor a Q (-1) (1 / t) N =
        watsonStandardPrefactor a Q (1 / t) (-1) N := by
    unfold watsonStandardPrefactor
    ring
  have hhom := watsonStandardPrefactor_eq_homogeneous
    a Q (-1) t N (by norm_num) ht
  rw [hswap, hhom]
  unfold extendedPrefactor watsonHomogeneousPrefactor
  dsimp only [Q]
  ring_nf

/-!
## Regularity and finite endpoint

Every denominator is checked before continuity transfers the regular Watson
identity to `a=1, t=0`.  Thus Lean's totalized division is never used to assign
a value to a singular source expression.
-/

/-- On the source disk and for nonzero `q`, every factor in the transformed
summand denominator remains nonzero at the homogeneous endpoint. -/
theorem extendedFourDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourDenominator q 1 0 N k ≠ 0 := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 :=
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.norm_sq_lt_one q hq
  have hQpoch : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hqPoch : Upstream.finiteQPoch q Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hdeform :
      scaledInverseParameterDeformation Q (-Q⁻¹ ^ N) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero
      (pow_ne_zero k (neg_ne_zero.mpr
        (neg_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hQ0)))))
      (pow_ne_zero _ hQ0)
  unfold extendedFourDenominator
  dsimp only [Q]
  simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero hQpoch hqPoch) hzero)
    hdeform

/-- The finite prefactor denominator is regular at `a=1, t=0`. -/
theorem extendedPrefactorDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedPrefactorDenominator q 1 0 N ≠ 0 := by
  have hQ : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.norm_sq_lt_one q hq
  have hnegQ := finiteQPoch_ne_zero_of_norm_lt_one
    (-(q ^ 2)) (q ^ 2) (by simpa using hQ) hQ N
  have hzero : Upstream.finiteQPoch (0 : ℂ) (q ^ 2) N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  unfold extendedPrefactorDenominator
  simpa using mul_ne_zero hnegQ hzero

/-- Each transformed summand extends continuously along the diagonal endpoint
path `a=1+t`. -/
theorem continuousAt_extendedFourTerm_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedFourTerm q (1 + t) t N k) 0 := by
  have hden := extendedFourDenominator_endpoint_ne_zero q hq0 hq N k
  unfold extendedFourTerm
  dsimp only
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

/-- The finite transformed sum inherits endpoint continuity term by term. -/
theorem continuousAt_extendedFourSum_endpointPath
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedFourSum q (1 + t) t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  exact continuousAt_extendedFourTerm_endpointPath q hq0 hq N k

/-- The finite Watson prefactor is continuous along the same endpoint path. -/
theorem continuousAt_extendedPrefactor_endpointPath
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt
      (fun t : ℂ => extendedPrefactor q (1 + t) t N) 0 := by
  have hden := extendedPrefactorDenominator_endpoint_ne_zero q hq N
  unfold extendedPrefactor
  dsimp only
  fun_prop (disch := simpa [extendedPrefactorDenominator] using hden)

/-- Regularity of the standard finite Watson specialization after exchanging
the two symmetric numerator parameters. -/
def SpecializedRegularAt
    (q a t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular a (q ^ 2) q (1 / t) (-1) (1 / t) N

/-- Entry 4.2.7 supplies every regularity field that is invariant under the
parameter exchange; only the asymmetric terminating denominator is new. -/
theorem specializedRegularAt_of_old
    (q a t : ℂ) (N : ℕ)
    (hold : RNotes.PartII.Chapter04.Entry_4_2_7.Watson.SpecializedRegularAt q a t N)
    (hterm : Upstream.finiteQPoch
      ((-1) * (1 / t) * (q ^ 2)⁻¹ ^ N / a) (q ^ 2) N ≠ 0) :
    SpecializedRegularAt q a t N := by
  unfold RNotes.PartII.Chapter04.Entry_4_2_7.Watson.SpecializedRegularAt at hold
  unfold SpecializedRegularAt
  rcases hold.scalars with ⟨ha, hQ, hb, hc, hd, he, h1a⟩
  rcases hold.upperN with ⟨hub, huc, hud, hue⟩
  rcases hold.lowerN with ⟨hlb, hlc, hld, hle⟩
  rcases hold.balanceN1 with ⟨hbc, hde⟩
  exact
    { scalars := ⟨ha, hQ, hd, hc, hb, he, h1a⟩
      qN := hold.qN
      aq2N1 := hold.aq2N1
      upperN := ⟨hud, huc, hub, hue⟩
      lowerN := ⟨hld, hlc, hlb, hle⟩
      balanceN1 := ⟨hde, hbc⟩
      terminatingFourN := hterm }

/-- Watson's terminating transformation in the regular locus, expressed with
the homogeneous transformed side needed by Entry 4.2.10. -/
theorem extendedFiniteIdentity_of_regular
    (q a t : ℂ) (N : ℕ)
    (hq : q ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0)
    (h1a : 1 - a ≠ 0)
    (hreg : SpecializedRegularAt q a t N) :
    RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum q a t N =
      extendedPrefactor q a t N * extendedFourSum q a t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    a (q ^ 2) q (1 / t) (-1) (1 / t) N hreg
  calc
    RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum q a t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            a (q ^ 2) q (1 / t) (-1) (1 / t) N k := by
      unfold RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard q a t N k hq ht h1a
    _ = watsonStandardPrefactor a (q ^ 2) (-1) (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            a (q ^ 2) q (1 / t) (-1) (1 / t) N k := hwatson
    _ = extendedPrefactor q a t N * extendedFourSum q a t N := by
      rw [← extendedPrefactor_eq_standard q a t N ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard q a t N k hq ha ht).symm

/-- The canonical scale `t=Q^(M+1)` eventually avoids the one new terminating
denominator as well as all regularity conditions inherited from Entry 4.2.7. -/
theorem eventually_specializedRegularAt_canonical
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt q
        (1 + (q ^ 2) ^ (M + 1)) ((q ^ 2) ^ (M + 1)) N := by
  let Q : ℂ := q ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  let a : ℕ → ℂ := fun M => 1 + u M
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 :=
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.norm_sq_lt_one q hq
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0
  have ha0 : ∀ M, a M ≠ 0 := by
    intro M hzero
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    have huNorm : ‖u M‖ < 1 := by
      dsimp [u]
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
    linarith
  have ha : Tendsto a atTop (nhds 1) := by
    simpa [a] using tendsto_const_nhds.add hu
  have hv : Tendsto (fun M => a M * u M) atTop (nhds 0) := by
    simpa using ha.mul hu
  have hv0 : ∀ M, a M * u M ≠ 0 :=
    fun M => mul_ne_zero (ha0 M) (hu0 M)
  have hC : -(Q⁻¹ ^ N) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hQ0))
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hv hv0 Q (-(Q⁻¹ ^ N)) 1 hQ0 hC one_ne_zero N
  have hold := RNotes.PartII.Chapter04.Entry_4_2_7.Watson.eventually_specializedRegularAt_canonical q hq0 hq N
  filter_upwards [hold, htermEvent] with M hOldM htermM
  apply specializedRegularAt_of_old q (a M) (u M) N hOldM
  have hparam :
      (-1) * (1 / u M) * Q⁻¹ ^ N / a M =
        (-(Q⁻¹ ^ N)) / (1 * (a M * u M)) := by
    field_simp [ha0 M, hu0 M]
  rw [show q ^ 2 = Q by rfl, hparam]
  exact htermM

/-- Continuity along the canonical regular path transports the terminating
Watson identity to the simultaneous endpoint `a=1, t=0`. -/
theorem extendedFiniteIdentity_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum q 1 0 N =
      extendedPrefactor q 1 0 N * extendedFourSum q 1 0 N := by
  let u : ℕ → ℂ := fun M => (q ^ 2) ^ (M + 1)
  obtain ⟨hu, _hu0⟩ :=
    RNotes.PartII.Chapter03.Entry_3_4_2.canonicalTauPath_eventually hq0 hq
  have hu0 : ∀ M, u M ≠ 0 := by
    intro M
    exact pow_ne_zero _ (pow_ne_zero 2 hq0)
  have hreg := eventually_specializedRegularAt_canonical q hq0 hq N
  have ha0 : ∀ M, 1 + u M ≠ 0 := by
    intro M hzero
    have hQ : ‖q ^ 2‖ < 1 :=
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.norm_sq_lt_one q hq
    have huNorm : ‖u M‖ < 1 := by
      dsimp [u]
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (q ^ 2)) hQ (by omega)
    have huEq : u M = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm huEq
    rw [norm_neg, norm_one] at hnorm
    linarith
  have heq : ∀ᶠ M in atTop,
      RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum q (1 + u M) (u M) N =
        extendedPrefactor q (1 + u M) (u M) N *
          extendedFourSum q (1 + u M) (u M) N := by
    filter_upwards [hreg] with M hM
    have h1a : 1 - (1 + u M) ≠ 0 := by
      simpa using neg_ne_zero.mpr (hu0 M)
    exact extendedFiniteIdentity_of_regular
      q (1 + u M) (u M) N hq0 (ha0 M) (hu0 M) h1a hM
  have hleft :=
    (RNotes.PartII.Chapter04.Entry_4_2_7.Watson.continuousAt_extendedEightSum_endpointPath q hq N).tendsto.comp hu
  have hpref :=
    (continuousAt_extendedPrefactor_endpointPath q hq N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpointPath q hq0 hq N).tendsto.comp hu
  have hleft' : Tendsto
      (fun M => RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum q (1 + u M) (u M) N)
      atTop (nhds (RNotes.PartII.Chapter04.Entry_4_2_7.Watson.extendedEightSum q 1 0 N)) := by
    first | exact hleft | (have hsimpa_aux := hleft; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hleft; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hleft
  have hright' : Tendsto
      (fun M => extendedPrefactor q (1 + u M) (u M) N *
        extendedFourSum q (1 + u M) (u M) N)
      atTop (nhds (extendedPrefactor q 1 0 N *
        extendedFourSum q 1 0 N)) := by
    simpa using hpref.mul hfour
  exact tendsto_nhds_unique hleft'
    (hright'.congr' (heq.mono fun _ h => h.symm))

end RNotes.PartII.Chapter04.Entry_4_2_10.Watson


