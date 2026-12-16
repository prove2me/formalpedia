-- Prove2me | Definitions.hex_8f.hex_d8.Def_RNotes_PartII_Chapter04_Entry_4_2_13_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_13_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:10:28.837451+00:00
-- url     : https://prove2.me/theorems/8fd8635f-bea4-58d9-85f6-55a112fd31a0
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_13_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_13_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_13_Watson of the rnote repository at ff7e780a.

import Definitions.hex_fa.hex_7a.Def_RNotes_PartII_Chapter04_Entry_4_2_11_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.13: finite Watson specialization

Entry 4.2.13 exchanges the finite Watson parameters `beta=-q^2` and
`delta=q` used for Entry 4.2.11.  The very-well-poised side is symmetric in
this exchange, so its finite theta kernel is reused.  The transformed side
and product prefactor are asymmetric and are reconstructed here in
homogeneous reciprocal coordinates.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_13.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-! ## Homogeneous transformed side -/

/-- The homogeneous transformed summand after setting `beta=q` and
`delta=-q^2`.  The two polynomial deformations retain the limits of the
parameters denoted `gamma, epsilon -> infinity` in the source. -/
noncomputable def extendedFourTerm
    (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      scaledInverseParameterDeformation Q 1 t k *
      Upstream.finiteQPoch (-Q) Q k *
      Upstream.finiteQPoch (q ^ 3 * t) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (q ^ 3) Q k *
      Upstream.finiteQPoch (Q ^ 2 * t) Q k *
      scaledInverseParameterDeformation Q (-(Q⁻¹ ^ N)) t k) *
    Q ^ k

/-- The terminating transformed sum at Watson cutoff `N`. -/
noncomputable def extendedFourSum (q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm q t N k

/-- Watson's finite product prefactor in the same homogeneous coordinates. -/
noncomputable def extendedPrefactor (q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q ^ 2) Q N *
      Upstream.finiteQPoch (-Q * t) Q N /
    (Upstream.finiteQPoch (-Q) Q N *
      Upstream.finiteQPoch (Q ^ 2 * t) Q N)

/-- The ordinary denominator whose endpoint regularity controls each
transformed summand. -/
noncomputable def extendedFourDenominator
    (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPochhammer Q k *
    Upstream.finiteQPoch (q ^ 3) Q k *
    Upstream.finiteQPoch (Q ^ 2 * t) Q k *
    scaledInverseParameterDeformation Q (-(Q⁻¹ ^ N)) t k

/-- The denominator of the finite Watson prefactor. -/
noncomputable def extendedPrefactorDenominator
    (q t : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (-Q) Q N *
    Upstream.finiteQPoch (Q ^ 2 * t) Q N

/-- Permuting the symmetric numerator parameters identifies the old finite
very-well-poised term with the source specialization for Entry 4.2.13. -/
theorem extendedEightTerm_eq_standard
    (q t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm q t N k =
      watsonStandardEightPhiTerm
        (q ^ 2) (q ^ 2) q (1 / t) (-(q ^ 2)) (1 / t) N k := by
  rw [RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm_eq_standard
    q t N k hq ht]
  unfold watsonStandardEightPhiTerm
  ring

/-- Away from the endpoint, the homogeneous transformed summand is exactly
Watson's standard `4phi3` coefficient in the source parameter order. -/
theorem extendedFourTerm_eq_standard
    (q t : ℂ) (N k : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm q t N k =
      watsonStandardFourPhiTerm
        (q ^ 2) (q ^ 2) q (1 / t) (-(q ^ 2)) (1 / t) N k := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hswap :
      watsonStandardFourPhiTerm Q Q q (1 / t) (-Q) (1 / t) N k =
        watsonStandardFourPhiTerm Q Q q (1 / t) (1 / t) (-Q) N k := by
    unfold watsonStandardFourPhiTerm
    ring
  have hhom := watsonStandardFourPhiTerm_eq_homogeneous
    Q Q q (1 / t) (-Q) t N k hQ0 ht
  have hc : Q * Q / (1 / t) = Q ^ 2 * t := by
    field_simp [ht]
  have hb : Q * Q / q = q ^ 3 := by
    dsimp [Q]
    field_simp [hq]
  have hbc : Q * Q / (q * (1 / t)) = q ^ 3 * t := by
    dsimp [Q]
    field_simp [hq, ht]
  have hC : (-Q) * Q⁻¹ ^ N / Q = -(Q⁻¹ ^ N) := by
    field_simp [hQ0]
  rw [hswap, hhom]
  unfold extendedFourTerm watsonHomogeneousFourPhiTerm
  dsimp only [Q]
  rw [hb, hc, hbc, hC]

/-- The homogeneous finite product is Watson's standard prefactor for every
nonzero reciprocal scale. -/
theorem extendedPrefactor_eq_standard
    (q t : ℂ) (N : ℕ) (hq : q ≠ 0) (ht : t ≠ 0) :
    extendedPrefactor q t N =
      watsonStandardPrefactor (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) N := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hswap :
      watsonStandardPrefactor Q Q (-Q) (1 / t) N =
        watsonStandardPrefactor Q Q (1 / t) (-Q) N := by
    unfold watsonStandardPrefactor
    ring
  have hhom := watsonStandardPrefactor_eq_homogeneous
    Q Q (-Q) t N (neg_ne_zero.mpr hQ0) ht
  have hneg : Q * Q * t / -Q = -Q * t := by
    field_simp [hQ0]
  have hquot : Q * Q / -Q = -Q := by
    field_simp [hQ0]
  rw [hswap, hhom]
  unfold extendedPrefactor watsonHomogeneousPrefactor
  dsimp only [Q]
  rw [hneg, hquot]
  simp only [Q]
  ring_nf

/-! ## Endpoint regularity and finite identity -/

/-- Every factor in the transformed denominator is nonzero at the
homogeneous endpoint when `q` is a nonzero point of the source disk. -/
theorem extendedFourDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourDenominator q 0 N k ≠ 0 := by
  let Q := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : Upstream.finiteQPoch (q ^ 3) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) Q hq3norm hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hdeform :
      scaledInverseParameterDeformation Q (-(Q⁻¹ ^ N)) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero
      (pow_ne_zero k (neg_ne_zero.mpr
        (neg_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hQ0)))))
      (pow_ne_zero _ hQ0)
  unfold extendedFourDenominator
  dsimp only [Q]
  simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero hhammer hq3) hzero)
    hdeform

/-- The finite product denominator is regular at the same endpoint. -/
theorem extendedPrefactorDenominator_endpoint_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedPrefactorDenominator q 0 N ≠ 0 := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hnegQ : Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-(q ^ 2)) (q ^ 2)
      (by simpa using hQ) hQ N
  have hzero : Upstream.finiteQPoch (0 : ℂ) (q ^ 2) N ≠ 0 := by
    simp [Upstream.finiteQPoch]
  unfold extendedPrefactorDenominator
  simpa using mul_ne_zero hnegQ hzero

/-- Each homogenized transformed coefficient extends continuously to the
common zero-scale endpoint. -/
theorem continuousAt_extendedFourTerm_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourTerm q t N k) 0 := by
  have hden := extendedFourDenominator_endpoint_ne_zero q hq0 hq N k
  unfold extendedFourTerm
  dsimp only
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

/-- The finite transformed sum inherits endpoint continuity term by term. -/
theorem continuousAt_extendedFourSum_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourSum q t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  exact continuousAt_extendedFourTerm_endpoint q hq0 hq N k

/-- The finite Watson prefactor extends continuously to the homogeneous
endpoint. -/
theorem continuousAt_extendedPrefactor_endpoint
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedPrefactor q t N) 0 := by
  have hden := extendedPrefactorDenominator_endpoint_ne_zero q hq N
  unfold extendedPrefactor
  dsimp only
  fun_prop (disch := simpa [extendedPrefactorDenominator] using hden)

/-- Regularity of the source's standard Watson specialization before the two
reciprocal parameters reach infinity. -/
def SpecializedRegularAt (q t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular
    (q ^ 2) (q ^ 2) q (1 / t) (-(q ^ 2)) (1 / t) N

/-- All regularity fields symmetric under the parameter exchange come from
Entry 4.2.11; only the asymmetric terminating denominator is replaced. -/
theorem specializedRegularAt_of_old
    (q t : ℂ) (N : ℕ)
    (hold : RNotes.PartII.Chapter04.Entry_4_2_11.Watson.SpecializedRegularAt
      q t N)
    (hterm : Upstream.finiteQPoch
      ((-(q ^ 2)) * (1 / t) * (q ^ 2)⁻¹ ^ N / (q ^ 2))
        (q ^ 2) N ≠ 0) :
    SpecializedRegularAt q t N := by
  unfold RNotes.PartII.Chapter04.Entry_4_2_11.Watson.SpecializedRegularAt at hold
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

/-- Watson's regular finite identity, with the symmetric old left side and
the new transformed side. -/
theorem extendedFiniteIdentity_of_regular
    (q t : ℂ) (N : ℕ) (hq : q ≠ 0) (ht : t ≠ 0)
    (hreg : SpecializedRegularAt q t N) :
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightSum q t N =
      extendedPrefactor q t N * extendedFourSum q t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    (q ^ 2) (q ^ 2) q (1 / t) (-(q ^ 2)) (1 / t) N hreg
  calc
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightSum q t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            (q ^ 2) (q ^ 2) q (1 / t) (-(q ^ 2)) (1 / t) N k := by
      unfold RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightSum
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard q t N k hq ht
    _ = watsonStandardPrefactor (q ^ 2) (q ^ 2) (-(q ^ 2)) (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            (q ^ 2) (q ^ 2) q (1 / t) (-(q ^ 2)) (1 / t) N k := hwatson
    _ = extendedPrefactor q t N * extendedFourSum q t N := by
      rw [← extendedPrefactor_eq_standard q t N hq ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard q t N k hq ht).symm

/-- The canonical reciprocal scale avoids the one new terminating
denominator in addition to every pole already excluded for Entry 4.2.11. -/
theorem eventually_specializedRegularAt_canonical
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt q ((q ^ 2) ^ (M + 1)) N := by
  let Q : ℂ := q ^ 2
  let u : ℕ → ℂ := fun M => Q ^ (M + 1)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hQ0
  have hC : -(Q⁻¹ ^ N) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero N (inv_ne_zero hQ0))
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 Q (-(Q⁻¹ ^ N)) 1 hQ0 hC one_ne_zero N
  have hold :=
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.eventually_specializedRegularAt_canonical
      q hq0 hq N
  filter_upwards [hold, htermEvent] with M hOldM htermM
  apply specializedRegularAt_of_old q (u M) N hOldM
  have hparam :
      (-Q) * (1 / u M) * Q⁻¹ ^ N / Q =
        (-(Q⁻¹ ^ N)) / (1 * u M) := by
    field_simp [hQ0, hu0 M]
  rw [show q ^ 2 = Q by rfl, hparam]
  exact htermM

/-- Continuity along the canonical regular path transports the terminating
identity to the simultaneous reciprocal endpoint. -/
theorem extendedFiniteIdentity_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightSum q 0 N =
      extendedPrefactor q 0 N * extendedFourSum q 0 N := by
  let u : ℕ → ℂ := fun M => (q ^ 2) ^ (M + 1)
  obtain ⟨hu, hu0⟩ := canonicalTauPath_eventually hq0 hq
  have hreg := eventually_specializedRegularAt_canonical q hq0 hq N
  have heq : ∀ᶠ M in atTop,
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightSum q (u M) N =
        extendedPrefactor q (u M) N * extendedFourSum q (u M) N := by
    filter_upwards [hreg] with M hM
    exact extendedFiniteIdentity_of_regular q (u M) N hq0 (hu0 M) hM
  have hleft :=
    (RNotes.PartII.Chapter04.Entry_4_2_11.Watson.continuousAt_extendedEightSum_endpoint
      q hq N).tendsto.comp hu
  have hpref := (continuousAt_extendedPrefactor_endpoint q hq N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpoint q hq0 hq N).tendsto.comp hu
  exact tendsto_nhds_unique hleft
    ((hpref.mul hfour).congr' (heq.mono fun _ h => h.symm))

end RNotes.PartII.Chapter04.Entry_4_2_13.Watson


