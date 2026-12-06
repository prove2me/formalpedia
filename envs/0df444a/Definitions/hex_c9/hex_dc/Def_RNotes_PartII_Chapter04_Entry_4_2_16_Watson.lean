-- Prove2me | Definitions.hex_c9.hex_dc.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Watson
-- name    : RNotes_PartII_Chapter04_Entry_4_2_16_Watson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:42:27.879003+00:00
-- url     : https://prove2.me/theorems/c9dcd1d1-0f00-5e7b-a6fb-6a0e6e410d67
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_16_Watson
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_16_Watson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_16_Watson of the rnote repository at 10f18208.

import Definitions.hex_0b.hex_32.Def_RNotes_PartII_Chapter04_Entry_4_2_8_Watson

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.16: finite Watson specialization

The source sets Watson's parameters to `alpha=a*b`, `beta=-a`, and
`gamma=-b`, then sends `delta` and `epsilon` to infinity.  A single
homogeneous coordinate `t` represents the diagonal path
`delta=epsilon=1/t`.  The two reciprocal upper products absorb the square of
`t` in Watson's argument before the endpoint `t=0` is taken.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_16.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-- The homogeneous terminating `8phi7` summand. -/
noncomputable def extendedEightTerm
    (a b q t : ℂ) (N k : ℕ) : ℂ :=
  let A := a * b
  vwpContinuation A q k *
    ((Upstream.finiteQPoch (-a) q k *
        Upstream.finiteQPoch (-b) q k *
        scaledInverseParameterDeformation q 1 t k ^ 2 *
        Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
      (Upstream.finiteQPoch q q k *
        Upstream.finiteQPoch (-b * q) q k *
        Upstream.finiteQPoch (-a * q) q k *
        Upstream.finiteQPoch (A * q * t) q k ^ 2 *
        Upstream.finiteQPoch (A * q ^ (N + 1)) q k)) *
    (A * q ^ (N + 2)) ^ k

/-- The terminating very-well-poised side in the homogeneous reciprocal
coordinate. -/
noncomputable def extendedEightSum
    (a b q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedEightTerm a b q t N k

/-- The homogeneous transformed `4phi3` summand. -/
noncomputable def extendedFourTerm
    (a b q t : ℂ) (N k : ℕ) : ℂ :=
  let A := a * b
  (Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      scaledInverseParameterDeformation q 1 t k ^ 2 *
      Upstream.finiteQPoch q q k) /
    (Upstream.finiteQPochhammer q k *
      Upstream.finiteQPoch (-b * q) q k *
      Upstream.finiteQPoch (-a * q) q k *
      scaledInverseParameterDeformation q (q⁻¹ ^ N / A) (t ^ 2) k) *
    q ^ k

/-- The terminating transformed side in the same homogeneous coordinate. -/
noncomputable def extendedFourSum
    (a b q t : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), extendedFourTerm a b q t N k

/-- Watson's finite product prefactor in the same homogeneous coordinate. -/
noncomputable def extendedPrefactor
    (a b q t : ℂ) (N : ℕ) : ℂ :=
  let A := a * b
  Upstream.finiteQPoch (A * q) q N *
      Upstream.finiteQPoch (A * q * t ^ 2) q N /
    (Upstream.finiteQPoch (A * q * t) q N ^ 2)

/-- The full denominator of the homogeneous `8phi7` coefficient.  Naming it
separately isolates the nonvanishing needed for endpoint continuity. -/
noncomputable def extendedEightDenominator
    (a b q t : ℂ) (N k : ℕ) : ℂ :=
  let A := a * b
  Upstream.finiteQPoch q q k *
    Upstream.finiteQPoch (-b * q) q k *
    Upstream.finiteQPoch (-a * q) q k *
    Upstream.finiteQPoch (A * q * t) q k ^ 2 *
    Upstream.finiteQPoch (A * q ^ (N + 1)) q k

/-- The full denominator of the homogeneous transformed coefficient. -/
noncomputable def extendedFourDenominator
    (a b q t : ℂ) (N k : ℕ) : ℂ :=
  let A := a * b
  Upstream.finiteQPochhammer q k *
    Upstream.finiteQPoch (-b * q) q k *
    Upstream.finiteQPoch (-a * q) q k *
    scaledInverseParameterDeformation q (q⁻¹ ^ N / A) (t ^ 2) k

/-- The denominator of Watson's homogeneous finite prefactor. -/
noncomputable def extendedPrefactorDenominator
    (a b q t : ℂ) (N : ℕ) : ℂ :=
  let A := a * b
  Upstream.finiteQPoch (A * q * t) q N ^ 2

/-- Away from the homogeneous endpoint, the continued coefficient is
Watson's standard `8phi7` coefficient at the source parameters. -/
theorem extendedEightTerm_eq_standard
    (a b q t : ℂ) (N k : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (hA : 1 - a * b ≠ 0) :
    extendedEightTerm a b q t N k =
      watsonStandardEightPhiTerm
        (a * b) q (-a) (-b) (1 / t) (1 / t) N k := by
  have hdeform := finitePoch_div_mul_pow_eq_scaledDeformation
    q 1 t ht k
  have hlowerD : a * b * q / (1 / t) = a * b * q * t := by
    field_simp [ht]
  have hlowerB : a * b * q / -a = -b * q := by
    field_simp [ha]
  have hlowerC : a * b * q / -b = -a * q := by
    field_simp [hb]
  have harg :
      (a * b) ^ 2 * q ^ (N + 2) /
          ((-a) * (-b) * (1 / t) * (1 / t)) =
        (a * b * q ^ (N + 2)) * t ^ 2 := by
    field_simp [ha, hb, ht]
  unfold extendedEightTerm watsonStandardEightPhiTerm
  dsimp only
  rw [vwpContinuation_eq_standard (a * b) q hA k,
    hlowerB, hlowerC, hlowerD, harg, mul_pow]
  rw [← hdeform]
  have htPow : (t ^ 2) ^ k = t ^ k * t ^ k := by
    rw [show t ^ 2 = t * t by ring, mul_pow]
  rw [show (a * b * q ^ (N + 2) * t ^ 2) ^ k =
      (a * b * q ^ (N + 2)) ^ k * (t ^ 2) ^ k by rw [mul_pow]]
  rw [htPow]
  simp only [div_eq_mul_inv, pow_two]
  ring

/-- Away from the endpoint, the transformed coefficient is Watson's
standard `4phi3` coefficient. -/
theorem extendedFourTerm_eq_standard
    (a b q t : ℂ) (N k : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    extendedFourTerm a b q t N k =
      watsonStandardFourPhiTerm
        (a * b) q (-a) (-b) (1 / t) (1 / t) N k := by
  have hA0 : a * b ≠ 0 := mul_ne_zero ha hb
  have hupper : a * b * q / ((-a) * (-b)) = q := by
    field_simp [ha, hb]
  have hlower :
      (1 / t) * (1 / t) * q⁻¹ ^ N / (a * b) =
        (q⁻¹ ^ N / (a * b)) / (t ^ 2) := by
    field_simp [ha, hb, ht]
  have hnum := finitePoch_div_mul_pow_eq_scaledDeformation
    q 1 t ht k
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hden := finitePoch_div_mul_pow_eq_scaledDeformation
    q (q⁻¹ ^ N / (a * b)) (t ^ 2) ht2 k
  unfold watsonStandardFourPhiTerm extendedFourTerm
  dsimp only
  rw [hupper, hlower]
  have htPow : (t ^ 2) ^ k = t ^ k * t ^ k := by
    rw [show t ^ 2 = t * t by ring, mul_pow]
  rw [← hnum, ← hden, htPow]
  field_simp [pow_ne_zero k ht, hA0]

theorem extendedPrefactor_eq_standard
    (a b q t : ℂ) (N : ℕ) (ht : t ≠ 0) :
    extendedPrefactor a b q t N =
      watsonStandardPrefactor (a * b) q (1 / t) (1 / t) N := by
  have hnum :
      a * b * q / ((1 / t) * (1 / t)) = a * b * q * t ^ 2 := by
    field_simp [ht]
  have hden : a * b * q / (1 / t) = a * b * q * t := by
    field_simp [ht]
  unfold extendedPrefactor watsonStandardPrefactor
  dsimp only
  rw [hnum, hden]
  simp [pow_two]

/-- Static nonvanishing data for the source parameters.  The four signed
families distinguish numerator zeros needed by Watson's quotient proof from
the two denominator families in the printed identity. -/
structure StaticRegular (a b q : ℂ) : Prop where
  a_ne : a ≠ 0
  b_ne : b ≠ 0
  one_sub_ab_ne : 1 - a * b ≠ 0
  abq : ∀ n : ℕ, Upstream.finiteQPoch (a * b * q) q n ≠ 0
  negA : ∀ n : ℕ, Upstream.finiteQPoch (-a) q n ≠ 0
  negB : ∀ n : ℕ, Upstream.finiteQPoch (-b) q n ≠ 0
  negAq : ∀ n : ℕ, Upstream.finiteQPoch (-a * q) q n ≠ 0
  negBq : ∀ n : ℕ, Upstream.finiteQPoch (-b * q) q n ≠ 0

/-- Watson's complete finite regularity predicate after substituting the two
reciprocal parameters `1/t`. -/
def SpecializedRegularAt (a b q t : ℂ) (N : ℕ) : Prop :=
  WatsonFiniteRegular (a * b) q (-a) (-b) (1 / t) (1 / t) N

theorem extendedEightDenominator_endpoint_ne_zero
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q)
    (N k : ℕ) :
    extendedEightDenominator a b q 0 N k ≠ 0 := by
  have hqk := finiteEulerPochhammer_ne_zero q hq k
  have htailTotal := hreg.abq (N + k)
  have htail :
      Upstream.finiteQPoch (a * b * q ^ (N + 1)) q k ≠ 0 := by
    have hsplit := finiteQPoch_add (a * b * q) q N k
    have hright :
        Upstream.finiteQPoch ((a * b * q) * q ^ N) q k ≠ 0 := by
      rw [hsplit] at htailTotal
      exact right_ne_zero_of_mul htailTotal
    convert hright using 1 <;> (try rfl)
    rw [pow_succ]
    ring
  simp only [extendedEightDenominator, mul_zero]
  have hzero : Upstream.finiteQPoch (0 : ℂ) q k ≠ 0 := by
    simp [Upstream.finiteQPoch]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero hqk (hreg.negBq k)) (hreg.negAq k))
      (pow_ne_zero 2 hzero)) htail

theorem extendedFourDenominator_endpoint_ne_zero
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N k : ℕ) :
    extendedFourDenominator a b q 0 N k ≠ 0 := by
  have hA0 : a * b ≠ 0 := mul_ne_zero hreg.a_ne hreg.b_ne
  have hhammer : Upstream.finiteQPochhammer q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero q hq k
  have hC : q⁻¹ ^ N / (a * b) ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hA0
  have hdeform :
      scaledInverseParameterDeformation q (q⁻¹ ^ N / (a * b)) 0 k ≠ 0 := by
    rw [scaledInverseParameterDeformation_at_zero]
    exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hhammer (hreg.negBq k)) (hreg.negAq k))
    (by simpa using hdeform)

theorem extendedPrefactorDenominator_endpoint_ne_zero
    (a b q : ℂ) (N : ℕ) :
    extendedPrefactorDenominator a b q 0 N ≠ 0 := by
  simp [extendedPrefactorDenominator, Upstream.finiteQPoch]

theorem continuousAt_extendedEightSum_endpoint
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q)
    (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedEightSum a b q t N) 0 := by
  unfold extendedEightSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedEightDenominator_endpoint_ne_zero
    a b q hq hreg N k
  unfold extendedEightTerm
  fun_prop (disch := simpa [extendedEightDenominator] using hden)

theorem continuousAt_extendedFourSum_endpoint
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedFourSum a b q t N) 0 := by
  unfold extendedFourSum
  apply continuousAt_finset_sum
  intro k _hk
  have hden := extendedFourDenominator_endpoint_ne_zero
    a b q hq0 hq hreg N k
  unfold extendedFourTerm
  fun_prop (disch := simpa [extendedFourDenominator] using hden)

theorem continuousAt_extendedPrefactor_endpoint
    (a b q : ℂ) (N : ℕ) :
    ContinuousAt (fun t : ℂ => extendedPrefactor a b q t N) 0 := by
  have hden := extendedPrefactorDenominator_endpoint_ne_zero a b q N
  unfold extendedPrefactor
  fun_prop (disch := simpa [extendedPrefactorDenominator] using hden)

theorem extendedFiniteIdentity_of_regular
    (a b q t : ℂ) (N : ℕ) (ht : t ≠ 0)
    (hreg : StaticRegular a b q)
    (hwatson : SpecializedRegularAt a b q t N) :
    extendedEightSum a b q t N =
      extendedPrefactor a b q t N * extendedFourSum a b q t N := by
  have hstandard := finiteWatsonStandardIdentity_of_regular
    (a * b) q (-a) (-b) (1 / t) (1 / t) N hwatson
  calc
    extendedEightSum a b q t N =
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardEightPhiTerm
            (a * b) q (-a) (-b) (1 / t) (1 / t) N k := by
      apply Finset.sum_congr rfl
      intro k _hk
      exact extendedEightTerm_eq_standard a b q t N k
        hreg.a_ne hreg.b_ne ht hreg.one_sub_ab_ne
    _ = watsonStandardPrefactor (a * b) q (1 / t) (1 / t) N *
        ∑ k ∈ Finset.range (N + 1),
          watsonStandardFourPhiTerm
            (a * b) q (-a) (-b) (1 / t) (1 / t) N k := hstandard
    _ = extendedPrefactor a b q t N * extendedFourSum a b q t N := by
      rw [← extendedPrefactor_eq_standard a b q t N ht]
      unfold extendedFourSum
      congr 1
      apply Finset.sum_congr rfl
      intro k _hk
      exact (extendedFourTerm_eq_standard a b q t N k
        hreg.a_ne hreg.b_ne ht).symm

theorem eventually_specializedRegularAt_canonical
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N : ℕ) :
    ∀ᶠ M in atTop,
      SpecializedRegularAt a b q (q ^ (M + 1)) N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  let v : ℕ → ℂ := fun M => u M ^ 2
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)
  have hu0 : ∀ M, u M ≠ 0 := fun M => pow_ne_zero _ hq0
  have hv : Tendsto v atTop (nhds 0) := by
    simpa [v] using hu.pow 2
  have hv0 : ∀ M, v M ≠ 0 := fun M => pow_ne_zero 2 (hu0 M)
  have hA0 : a * b ≠ 0 := mul_ne_zero hreg.a_ne hreg.b_ne
  have hqN := finiteEulerPochhammer_ne_zero q hq N
  have hqN1 := finiteEulerPochhammer_ne_zero q hq (N + 1)
  have hdEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hu hu0 q 1 1 hq0 one_ne_zero one_ne_zero N
  have hlowerEvent := eventually_finiteQPoch_linear_ne_zero
    hu (a * b * q) q N
  have hbalanceEvent := eventually_finiteQPoch_linear_ne_zero
    hv (a * b * q) q (N + 1)
  have hC : q⁻¹ ^ N / (a * b) ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hA0
  have htermEvent := eventually_finiteQPoch_reciprocal_linear_ne_zero
    hv hv0 q (q⁻¹ ^ N / (a * b)) 1 hq0 hC one_ne_zero N
  filter_upwards [hdEvent, hlowerEvent, hbalanceEvent, htermEvent] with
    M hdM hlowerM hbalanceM htermM
  have huM := hu0 M
  have hupper :
      Upstream.finiteQPoch (1 / u M) q N ≠ 0 := by
    simpa only [one_mul] using hdM
  have hlower :
      Upstream.finiteQPoch (a * b * q / (1 / u M)) q N ≠ 0 := by
    convert hlowerM using 2 <;> (try rfl) <;> field_simp [huM] <;> ring
  have hbalance :
      Upstream.finiteQPoch
          (a * b * q / ((1 / u M) * (1 / u M))) q (N + 1) ≠ 0 := by
    convert hbalanceM using 2 <;> (try rfl) <;> field_simp [huM] <;> ring
  have hterm :
      Upstream.finiteQPoch
          ((1 / u M) * (1 / u M) * q⁻¹ ^ N / (a * b)) q N ≠ 0 := by
    have hvM : v M = u M ^ 2 := rfl
    rw [hvM] at htermM
    convert htermM using 2 <;> (try rfl) <;> field_simp [huM, hA0] <;> ring
  unfold SpecializedRegularAt
  refine
    { scalars := ⟨hA0, hq0, neg_ne_zero.mpr hreg.a_ne,
        neg_ne_zero.mpr hreg.b_ne, div_ne_zero one_ne_zero huM,
        div_ne_zero one_ne_zero huM, hreg.one_sub_ab_ne⟩
      qN := hqN
      aq2N1 := hreg.abq (2 * N + 1)
      upperN := ⟨hreg.negA N, hreg.negB N, hupper, hupper⟩
      lowerN := ⟨?_, ?_, hlower, hlower⟩
      balanceN1 := ⟨?_, hbalance⟩
      terminatingFourN := hterm }
  · convert hreg.negBq N using 2 <;> (try rfl) <;> field_simp [hreg.a_ne] <;> ring
  · convert hreg.negAq N using 2 <;> (try rfl) <;> field_simp [hreg.b_ne] <;> ring
  · convert hqN1 using 2 <;> (try rfl) <;> field_simp [hreg.a_ne, hreg.b_ne] <;> ring

/-- The finite Watson identity after the two infinite parameters have reached
their homogeneous endpoint. -/
theorem extendedFiniteIdentity_endpoint
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N : ℕ) :
    extendedEightSum a b q 0 N =
      extendedPrefactor a b q 0 N * extendedFourSum a b q 0 N := by
  let u : ℕ → ℂ := fun M => q ^ (M + 1)
  have hu : Tendsto u atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 1)
  have heq : ∀ᶠ M in atTop,
      extendedEightSum a b q (u M) N =
        extendedPrefactor a b q (u M) N *
          extendedFourSum a b q (u M) N := by
    filter_upwards [eventually_specializedRegularAt_canonical
      a b q hq0 hq hreg N] with M hM
    exact extendedFiniteIdentity_of_regular a b q (u M) N
      (pow_ne_zero _ hq0) hreg hM
  have hleft :=
    (continuousAt_extendedEightSum_endpoint a b q hq hreg N).tendsto.comp hu
  have hpref :=
    (continuousAt_extendedPrefactor_endpoint a b q N).tendsto.comp hu
  have hfour :=
    (continuousAt_extendedFourSum_endpoint a b q hq0 hq hreg N).tendsto.comp hu
  exact tendsto_nhds_unique hleft
    ((hpref.mul hfour).congr' (heq.mono fun _ h => h.symm))

end RNotes.PartII.Chapter04.Entry_4_2_16.Watson


