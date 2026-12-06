-- Prove2me | Definitions.hex_6f.hex_d5.Def_RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousEndpoint
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousEndpoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:48:20.052298+00:00
-- url     : https://prove2.me/theorems/6fd5b68d-c31d-544f-b451-9acb8b881e74
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_HomogeneousEndpoint
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_HomogeneousEndpoint` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_HomogeneousEndpoint of the rnote repository at 10f18208.

import Definitions.hex_8e.hex_99.Def_RNotes_PartII_Chapter03_Entry_3_4_2_HomogeneousWatson

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: continuity of the homogeneous finite endpoint

The homogeneous Watson expressions for Entry 3.4.2 are finite rational
functions of the polynomial coordinate `t=-tau*(q^2)^N`.  This file proves
their continuity at `tau=0` from denominator conditions stated on the exact
finite products that occur in those rational functions.

This is a purely finite step.  In particular, it neither assumes Watson's
identity at the singular conventional parameter nor invokes convergence of
an infinite q-product.  The latter will enter only when the explicit finite
denominator conditions are derived from the source admissibility record.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open Filter Topology
open Chapter02.LimitingSearsThomae

/-! ## Named homogeneous denominators -/

/-- The complete moving denominator of the homogeneous `8phi7` coefficient.
Naming the product makes the endpoint regularity assumption auditable and
keeps the continuity proof synchronized with the coefficient definition. -/
noncomputable def watsonHomogeneousEightPhiDenominator
    (a Q b c e t : ℂ) (L k : ℕ) : ℂ :=
  Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch (a * Q / b) Q k *
    Upstream.finiteQPoch (a * Q / c) Q k *
    Upstream.finiteQPoch (a * Q * t) Q k *
    Upstream.finiteQPoch (a * Q / e) Q k *
    Upstream.finiteQPoch (a * Q ^ (L + 1)) Q k

/-- The complete denominator of the homogeneous `4phi3` coefficient.  Its
last factor is the scaled deformation polynomial which replaced the lower
reciprocal q-Pochhammer. -/
noncomputable def watsonHomogeneousFourPhiDenominator
    (a Q b c e t : ℂ) (L k : ℕ) : ℂ :=
  Upstream.finiteQPochhammer Q k *
    Upstream.finiteQPoch (a * Q / b) Q k *
    Upstream.finiteQPoch (a * Q / c) Q k *
    scaledInverseParameterDeformation Q (e * Q⁻¹ ^ L / a) t k

/-- The denominator of the homogeneous finite Watson prefactor. -/
noncomputable def watsonHomogeneousPrefactorDenominator
    (a Q e t : ℂ) (L : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * Q * t) Q L *
    Upstream.finiteQPoch (a * Q / e) Q L

/-! ## Polynomial continuity -/

/-- A finite q-Pochhammer is polynomial, hence continuous, in its first
parameter. -/
@[fun_prop] theorem continuous_finiteQPoch_parameter (Q : ℂ) (k : ℕ) :
    Continuous (fun x : ℂ => Upstream.finiteQPoch x Q k) := by
  induction k with
  | zero =>
      simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ k ih =>
      simp only [Upstream.finiteQPoch_succ]
      fun_prop

/-- The scaled inverse-parameter deformation is a finite polynomial in its
homogeneous coordinate. -/
@[fun_prop] theorem continuous_scaledInverseParameterDeformation_parameter
    (Q C : ℂ) (k : ℕ) :
    Continuous (fun t : ℂ =>
      scaledInverseParameterDeformation Q C t k) := by
  unfold scaledInverseParameterDeformation
  fun_prop

/-- The generic homogeneous `8phi7` coefficient is continuous at zero when
its exact denominator is nonzero there. -/
theorem continuousAt_watsonHomogeneousEightPhiTerm
    (a Q b c e : ℂ) (L k : ℕ)
    (hden : watsonHomogeneousEightPhiDenominator
      a Q b c e 0 L k ≠ 0) :
    ContinuousAt (fun t : ℂ =>
      watsonHomogeneousEightPhiTerm a Q b c e t L k) 0 := by
  unfold watsonHomogeneousEightPhiTerm
  fun_prop (disch := simpa [watsonHomogeneousEightPhiDenominator] using hden)

/-- The generic homogeneous `4phi3` coefficient is continuous at zero when
its polynomial denominator is nonzero there. -/
theorem continuousAt_watsonHomogeneousFourPhiTerm
    (a Q b c e : ℂ) (L k : ℕ)
    (hden : watsonHomogeneousFourPhiDenominator
      a Q b c e 0 L k ≠ 0) :
    ContinuousAt (fun t : ℂ =>
      watsonHomogeneousFourPhiTerm a Q b c e t L k) 0 := by
  unfold watsonHomogeneousFourPhiTerm
  fun_prop (disch := simpa [watsonHomogeneousFourPhiDenominator] using hden)

/-- The homogeneous finite prefactor is continuous at zero on its exact
denominator locus. -/
theorem continuousAt_watsonHomogeneousPrefactor
    (a Q e : ℂ) (L : ℕ)
    (hden : watsonHomogeneousPrefactorDenominator a Q e 0 L ≠ 0) :
    ContinuousAt (fun t : ℂ =>
      watsonHomogeneousPrefactor a Q e t L) 0 := by
  unfold watsonHomogeneousPrefactor
  fun_prop (disch := simpa [watsonHomogeneousPrefactorDenominator] using hden)

/-! ## Exact fixed-radius endpoint data -/

/-- Denominator conditions required to make every summand and the prefactor
continuous at the fixed radius `N`.  The fields quantify over all natural
indices; later source-admissibility lemmas can supply them uniformly from
nonzero infinite q-products. -/
structure FiniteHomogeneousEndpointRegular
    (a q : ℂ) (N : ℕ) : Prop where
  eightDen : ∀ k : ℕ,
    let Q := q ^ 2
    let A := a ^ 2 * Q
    watsonHomogeneousEightPhiDenominator
      (A * Q⁻¹ ^ (2 * N)) Q
      ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
      ((-a * q) * Q⁻¹ ^ N) 0 (2 * N) k ≠ 0
  fourDen : ∀ k : ℕ,
    let Q := q ^ 2
    let A := a ^ 2 * Q
    watsonHomogeneousFourPhiDenominator
      (A * Q⁻¹ ^ (2 * N)) Q
      ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
      ((-a * q) * Q⁻¹ ^ N) 0 (2 * N) k ≠ 0
  prefactorDen :
    let Q := q ^ 2
    let A := a ^ 2 * Q
    watsonHomogeneousPrefactorDenominator
      (A * Q⁻¹ ^ (2 * N)) Q
      ((-a * q) * Q⁻¹ ^ N) 0 (2 * N) ≠ 0

/-- The centered homogeneous coordinate depends linearly on `tau` and is
continuous at its zero endpoint. -/
theorem continuousAt_centeredHomogeneousParameter (q : ℂ) (N : ℕ) :
    ContinuousAt (fun τ : ℂ => centeredHomogeneousParameter q τ N) 0 := by
  unfold centeredHomogeneousParameter
  fun_prop

/-- Every centered homogeneous `8phi7` coefficient is continuous at zero
under the fixed-radius denominator package. -/
theorem continuousAt_centeredHomogeneousEightPhiTerm
    (a q : ℂ) (N : ℕ) (j : ℤ)
    (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun τ : ℂ =>
      centeredHomogeneousEightPhiTerm a q τ N j) 0 := by
  unfold centeredHomogeneousEightPhiTerm
  exact (continuousAt_watsonHomogeneousEightPhiTerm _ _ _ _ _ _ _
    (hreg.eightDen (Int.toNat ((N : ℤ) + j)))).comp_of_eq
      (continuousAt_centeredHomogeneousParameter q N) (by
        simp [centeredHomogeneousParameter])

/-- Every centered homogeneous `4phi3` coefficient is continuous at zero
under the same package. -/
theorem continuousAt_centeredHomogeneousFourPhiTerm
    (a q : ℂ) (N : ℕ) (j : ℤ)
    (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun τ : ℂ =>
      centeredHomogeneousFourPhiTerm a q τ N j) 0 := by
  unfold centeredHomogeneousFourPhiTerm
  exact (continuousAt_watsonHomogeneousFourPhiTerm _ _ _ _ _ _ _
    (hreg.fourDen (Int.toNat ((N : ℤ) + j)))).comp_of_eq
      (continuousAt_centeredHomogeneousParameter q N) (by
        simp [centeredHomogeneousParameter])

/-- The centered homogeneous prefactor is continuous at zero. -/
theorem continuousAt_centeredHomogeneousPrefactor
    (a q : ℂ) (N : ℕ)
    (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun τ : ℂ =>
      centeredHomogeneousPrefactor a q τ N) 0 := by
  unfold centeredHomogeneousPrefactor
  exact (continuousAt_watsonHomogeneousPrefactor _ _ _ _
    hreg.prefactorDen).comp_of_eq
      (continuousAt_centeredHomogeneousParameter q N) (by
        simp [centeredHomogeneousParameter])

/-- Finite sums preserve pointwise continuity. -/
theorem continuousAt_finset_sum
    {s : Finset ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) z := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuousAt_const :
        ContinuousAt (fun _ : ℂ => (0 : ℂ)) z)
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A finite sum of the centered homogeneous `8phi7` coefficients is
continuous at the endpoint. -/
theorem continuousAt_finiteHomogeneousEightPhiSum
    (a q : ℂ) (N : ℕ)
    (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun τ : ℂ =>
      finiteHomogeneousEightPhiSum a q τ N) 0 := by
  unfold finiteHomogeneousEightPhiSum
  apply ContinuousAt.add
  · apply continuousAt_finset_sum
    intro n hn
    exact continuousAt_centeredHomogeneousEightPhiTerm a q N (n : ℤ) hreg
  · apply continuousAt_finset_sum
    intro m hm
    exact continuousAt_centeredHomogeneousEightPhiTerm
      a q N (Int.negSucc m) hreg

/-- The centered homogeneous `4phi3` finite sum is likewise continuous. -/
theorem continuousAt_finiteHomogeneousFourPhiSum
    (a q : ℂ) (N : ℕ)
    (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun τ : ℂ =>
      finiteHomogeneousFourPhiSum a q τ N) 0 := by
  unfold finiteHomogeneousFourPhiSum
  apply ContinuousAt.add
  · apply continuousAt_finset_sum
    intro n hn
    exact continuousAt_centeredHomogeneousFourPhiTerm a q N (n : ℤ) hreg
  · apply continuousAt_finset_sum
    intro m hm
    exact continuousAt_centeredHomogeneousFourPhiTerm
      a q N (Int.negSucc m) hreg

/-- The abstract endpoint-transfer theorem with all finite continuity
hypotheses discharged by explicit denominator data. -/
theorem finiteWatsonHomogeneousIdentity_zero_of_endpoint_regular
    (a q : ℂ) (N : ℕ) (u : ℕ → ℂ)
    (ha : a ≠ 0) (hq : q ≠ 0)
    (hendpoint : FiniteHomogeneousEndpointRegular a q N)
    (hu : Tendsto u atTop (nhds 0))
    (hregular : ∀ᶠ M in atTop,
      u M ≠ 0 ∧ SpecializedWatsonRegularAt a q N (u M)) :
    finiteHomogeneousEightPhiSum a q 0 N =
      centeredHomogeneousPrefactor a q 0 N *
        finiteHomogeneousFourPhiSum a q 0 N := by
  exact finiteWatsonHomogeneousIdentity_zero_of_eventually_regular
    a q N u ha hq hu hregular
    (continuousAt_finiteHomogeneousEightPhiSum a q N hendpoint)
    (continuousAt_centeredHomogeneousPrefactor a q N hendpoint)
    (continuousAt_finiteHomogeneousFourPhiSum a q N hendpoint)

end RNotes.PartII.Chapter03.Entry_3_4_2


