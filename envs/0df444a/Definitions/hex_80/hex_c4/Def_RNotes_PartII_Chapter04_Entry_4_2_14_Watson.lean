-- Prove2me | Definitions.hex_80.hex_c4.Def_RNotes_PartII_Chapter04_Entry_4_2_14_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_14_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:10:43.59075+00:00
-- url     : https://prove2.me/theorems/80c4ee8c-dfec-5238-8759-352192327a39
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_14_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_14_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_14_Watson of the rnote repository at ff7e780a.

import Definitions.hex_fa.hex_7a.Def_RNotes_PartII_Chapter04_Entry_4_2_11_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.14: finite Watson specialization

The source uses Watson's terminating transformation at base `Q=q^2` with
`a=gamma=Q`, `delta=q`, and `beta, epsilon` tending to infinity.  Replacing
the fixed parameter `-Q` in Entry 4.2.11 by `Q` changes the finite
very-well-poised kernel only by `(-1)^k`; the transformed denominator becomes
the square `(Q;Q)_k^2`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_14.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

attribute [fun_prop]
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.continuous_qPoch_parameter
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.continuous_scaledInverseParameterDeformation_pair

/-! ## Homogeneous finite coefficients -/

/-- The Entry 4.2.11 homogeneous left coefficient with the sign change caused
by replacing its cancelled `-Q` parameter pair by `Q`. -/
noncomputable def extendedEightTerm (q t : ℂ) (N k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k *
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm q t N k

/-- The signed terminating very-well-poised sum. -/
noncomputable def extendedEightSum (q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm q t N k

/-- The homogeneous transformed coefficient for `gamma=Q`, with the two
reciprocal source parameters represented by their common scale `t`. -/
noncomputable def extendedFourTerm (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  (Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch q Q k *
      scaledInverseParameterDeformation Q 1 t k *
      Upstream.finiteQPoch (Q * t) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch Q Q k *
      Upstream.finiteQPoch (Q ^ 2 * t) Q k *
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ (N + 1)) t k) *
    Q ^ k

/-- The terminating transformed sum. -/
noncomputable def extendedFourSum (q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm q t N k

/-- The ordinary denominator controlling the transformed endpoint. -/
noncomputable def extendedFourDenominator (q t : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPochhammer Q k *
    Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch (Q ^ 2 * t) Q k *
    scaledInverseParameterDeformation Q (q * Q⁻¹ ^ (N + 1)) t k

/-- On the source disk, the signed reused coefficient is exactly Watson's
standard coefficient with `gamma=Q`. -/
theorem extendedEightTerm_eq_standard
    (q t : ℂ) (N k : ℕ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht : t ≠ 0) :
    extendedEightTerm q t N k =
      watsonStandardEightPhiTerm
        (q ^ 2) (q ^ 2) (q ^ 2) (1 / t) q (1 / t) N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hP : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hnegP : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  unfold extendedEightTerm
  rw [RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedEightTerm_eq_standard
    q t N k hq0 ht]
  unfold watsonStandardEightPhiTerm
  dsimp only [Q] at hP hnegP hQ0 ⊢
  field_simp [hP, hnegP, hQ0]
  rw [neg_pow]
  ring_nf
  have hsign : (-1 : ℂ) ^ (k * 2) = 1 := by
    rw [Nat.mul_comm, pow_mul]
    norm_num
  rw [hsign]
  ring

/-- Away from the endpoint, the new homogeneous transformed term is the
source's standard `4phi3` coefficient. -/
theorem extendedFourTerm_eq_standard
    (q t : ℂ) (N k : ℕ) (hq0 : q ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm q t N k =
      watsonStandardFourPhiTerm
        (q ^ 2) (q ^ 2) (q ^ 2) (1 / t) q (1 / t) N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hswap :
      watsonStandardFourPhiTerm Q Q Q (1 / t) q (1 / t) N k =
        watsonStandardFourPhiTerm Q Q Q (1 / t) (1 / t) q N k := by
    unfold watsonStandardFourPhiTerm
    ring
  have hhom := watsonStandardFourPhiTerm_eq_homogeneous
    Q Q Q (1 / t) q t N k hQ0 ht
  have hb : Q * Q / Q = Q := by field_simp [hQ0]
  have hc : Q * Q / (1 / t) = Q ^ 2 * t := by field_simp [ht]
  have hbc : Q * Q / (Q * (1 / t)) = Q * t := by
    field_simp [hQ0, ht]
  have hC : q * Q⁻¹ ^ N / Q = q * Q⁻¹ ^ (N + 1) := by
    field_simp [hQ0]
    rw [pow_succ]
    field_simp [hQ0]
  rw [hswap, hhom]
  unfold extendedFourTerm watsonHomogeneousFourPhiTerm
  dsimp only [Q]
  rw [hb, hc, hbc, hC]
  dsimp [Q]
  ring

/-! ## Endpoint regularity -/

/-- Every factor in the new transformed denominator is nonzero at `t=0`. -/
theorem extendedFourDenominator_endpoint_ne_zero
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourDenominator q 0 N k ≠ 0 := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hQpoch : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  have hC : q * Q⁻¹ ^ (N + 1) ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero _ (inv_ne_zero hQ0))
  have hdeform :
      scaledInverseParameterDeformation Q (q * Q⁻¹ ^ (N + 1)) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hQ0)
  unfold extendedFourDenominator
  dsimp only [Q]
  simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero hhammer hQpoch) hzero)
    hdeform

/-- The signed finite left sum is continuous at the reciprocal endpoint. -/
theorem continuousAt_extendedEightSum_endpoint
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedEightSum q t N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k _hk
  unfold extendedEightTerm
  exact continuousAt_const.mul
    (RNotes.PartII.Chapter04.Entry_4_2_11.Watson.continuousAt_extendedEightTerm_endpoint
      q hq N k)

/-- The transformed finite sum is continuous at the reciprocal endpoint. -/
theorem continuousAt_extendedFourSum_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourSum q t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedFourDenominator_endpoint_ne_zero q hq0 hq N k
  unfold extendedFourTerm
  dsimp only
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

/-- Regularity of the source specialization before the reciprocal parameters
reach infinity. -/
def SpecializedRegularAt (q t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular
    (q ^ 2) (q ^ 2) (q ^ 2) (1 / t) q (1 / t) N

/-- Replacing Entry 4.2.11's fixed `-Q` parameter by `Q` changes only the
corresponding upper, lower, and balanced finite products. -/
theorem specializedRegularAt_of_old
    (q t : ℂ) (N : ℕ)
    (hold : RNotes.PartII.Chapter04.Entry_4_2_11.Watson.SpecializedRegularAt
      q t N)
    (hbalance : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) / ((q ^ 2) * (1 / t))) (q ^ 2) (N + 1) ≠ 0) :
    SpecializedRegularAt q t N := by
  unfold RNotes.PartII.Chapter04.Entry_4_2_11.Watson.SpecializedRegularAt at hold
  unfold SpecializedRegularAt
  rcases hold.scalars with ⟨ha, hQ, _hb, hc, hd, he, h1a⟩
  rcases hold.upperN with ⟨_hub, huc, hud, hue⟩
  rcases hold.lowerN with ⟨_hlb, hlc, hld, hle⟩
  rcases hold.balanceN1 with ⟨_hbc, hde⟩
  have hlowerB : Upstream.finiteQPoch
      ((q ^ 2) * (q ^ 2) / (q ^ 2)) (q ^ 2) N ≠ 0 := by
    convert hold.qN using 1 <;> (try rfl)
    field_simp [hQ]
  exact
    { scalars := ⟨ha, hQ, hQ, hc, hd, he, h1a⟩
      qN := hold.qN
      aq2N1 := hold.aq2N1
      upperN := ⟨hold.qN, huc, hud, hue⟩
      lowerN := ⟨hlowerB, hlc, hld, hle⟩
      balanceN1 := ⟨hbalance, hde⟩
      terminatingFourN := hold.terminatingFourN }

/-- Watson's regular finite identity in the Entry 4.2.14 parameter order. -/
theorem extendedFiniteIdentity_of_regular
    (q t : ℂ) (N : ℕ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht : t ≠ 0)
    (hreg : SpecializedRegularAt q t N) :
    extendedEightSum q t N =
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedPrefactor q t N *
        extendedFourSum q t N := by
  have hwatson := finiteWatsonStandardIdentity_of_regular
    (q ^ 2) (q ^ 2) (q ^ 2) (1 / t) q (1 / t) N hreg
  calc
    extendedEightSum q t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            (q ^ 2) (q ^ 2) (q ^ 2) (1 / t) q (1 / t) N k := by
      unfold extendedEightSum
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard q t N k hq0 hq ht
    _ = watsonStandardPrefactor (q ^ 2) (q ^ 2) q (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            (q ^ 2) (q ^ 2) (q ^ 2) (1 / t) q (1 / t) N k := hwatson
    _ = RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedPrefactor q t N *
        extendedFourSum q t N := by
      rw [← RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedPrefactor_eq_standard
        q t N hq0 ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard q t N k hq0 ht).symm

/-- The canonical reciprocal path avoids the new balanced finite product in
addition to all poles already excluded for Entry 4.2.11. -/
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
  have hbalanceEvent := eventually_finiteQPoch_linear_ne_zero hu Q Q (N + 1)
  have hold :=
    RNotes.PartII.Chapter04.Entry_4_2_11.Watson.eventually_specializedRegularAt_canonical
      q hq0 hq N
  filter_upwards [hold, hbalanceEvent] with M hOldM hbalanceM
  apply specializedRegularAt_of_old q (u M) N hOldM
  have hparam : Q * Q / (Q * (1 / u M)) = Q * u M := by
    field_simp [hQ0, hu0 M]
  rw [show q ^ 2 = Q by rfl, hparam]
  exact hbalanceM

/-- Continuity transports the regular terminating identity to the common
zero-scale endpoint. -/
theorem extendedFiniteIdentity_endpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedEightSum q 0 N =
      RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedPrefactor q 0 N *
        extendedFourSum q 0 N := by
  let u : ℕ → ℂ := fun M => (q ^ 2) ^ (M + 1)
  obtain ⟨hu, hu0⟩ := canonicalTauPath_eventually hq0 hq
  have hreg := eventually_specializedRegularAt_canonical q hq0 hq N
  have heq : ∀ᶠ M in atTop,
      extendedEightSum q (u M) N =
        RNotes.PartII.Chapter04.Entry_4_2_11.Watson.extendedPrefactor q (u M) N *
          extendedFourSum q (u M) N := by
    filter_upwards [hreg] with M hM
    exact extendedFiniteIdentity_of_regular q (u M) N hq0 hq (hu0 M) hM
  have hleft := (continuousAt_extendedEightSum_endpoint q hq N).tendsto.comp hu
  have hpref :=
    (RNotes.PartII.Chapter04.Entry_4_2_11.Watson.continuousAt_extendedPrefactor_endpoint
      q hq N).tendsto.comp hu
  have hfour := (continuousAt_extendedFourSum_endpoint q hq0 hq N).tendsto.comp hu
  exact tendsto_nhds_unique hleft
    ((hpref.mul hfour).congr' (heq.mono fun _ h => h.symm))

end RNotes.PartII.Chapter04.Entry_4_2_14.Watson


