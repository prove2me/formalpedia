-- Prove2me | Definitions.hex_27.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointTerms
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_EndpointTerms
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:32:14.484237+00:00
-- url     : https://prove2.me/theorems/2796ecc5-2aad-57eb-a1b0-6c012e9c8779
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_EndpointTerms
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_EndpointTerms` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_EndpointTerms of the rnote repository at 10f18208.

import Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: explicit homogeneous endpoint coefficients

The previous modules justify the finite Watson identity at the homogeneous
value `tau=0`.  This file now evaluates that endpoint inside each generic
finite coefficient.  It deliberately keeps the passive q-Pochhammer factors
visible: the later Cauchy reflection will split them at the central index,
and premature cancellation would obscure both the positive and negative
source blocks.

The only moving factors have elementary endpoint values.  The upper
reciprocal product contributes `(-1)^k Q^(k choose 2)`, every ordinary
product with parameter proportional to the homogeneous coordinate becomes
`(0;Q)_k=1`, and the lower reciprocal product on the `4phi3` side contributes
the same triangular power with its own scale constant.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-! ## Generic endpoint terms -/

/-- The `8phi7` homogeneous coefficient with all occurrences of the endpoint
coordinate evaluated, but with every passive finite product left in Watson
order for subsequent centered splitting. -/
noncomputable def watsonEndpointEightPhiTerm
    (s Q b c e : ℂ) (L k : ℕ) : ℂ :=
  (1 - s * Q ^ (2 * k)) / (1 - s) *
    ((Upstream.finiteQPoch s Q k * Upstream.finiteQPoch b Q k *
        Upstream.finiteQPoch c Q k *
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) *
        Upstream.finiteQPoch e Q k *
        Upstream.finiteQPoch (Q⁻¹ ^ L) Q k) /
      (Upstream.finiteQPoch Q Q k *
        Upstream.finiteQPoch (s * Q / b) Q k *
        Upstream.finiteQPoch (s * Q / c) Q k *
        Upstream.finiteQPoch (s * Q / e) Q k *
        Upstream.finiteQPoch (s * Q ^ (L + 1)) Q k)) *
    (s ^ 2 * Q ^ (L + 2) / (b * c * e)) ^ k

/-- The `4phi3` endpoint coefficient.  The two signed triangular factors are
shown explicitly because their quotient is the finite algebraic remnant of
the canceled `t^-k` scales. -/
noncomputable def watsonEndpointFourPhiTerm
    (s Q b c e : ℂ) (L k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (Q⁻¹ ^ L) Q k *
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2)) *
      Upstream.finiteQPoch e Q k *
      Upstream.finiteQPoch (s * Q / (b * c)) Q k) /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (s * Q / b) Q k *
      Upstream.finiteQPoch (s * Q / c) Q k *
      ((-(e * Q⁻¹ ^ L / s)) ^ k * Q ^ Nat.choose k 2)) *
    Q ^ k

/-- Evaluation of the generic homogeneous `8phi7` coefficient at zero. -/
theorem watsonHomogeneousEightPhiTerm_at_zero
    (s Q b c e : ℂ) (L k : ℕ) :
    watsonHomogeneousEightPhiTerm s Q b c e 0 L k =
      watsonEndpointEightPhiTerm s Q b c e L k := by
  unfold watsonHomogeneousEightPhiTerm watsonEndpointEightPhiTerm
  rw [scaledInverseParameterDeformation_at_zero]
  simp [Upstream.finiteQPoch]

/-- Evaluation of the generic homogeneous `4phi3` coefficient at zero. -/
theorem watsonHomogeneousFourPhiTerm_at_zero
    (s Q b c e : ℂ) (L k : ℕ) :
    watsonHomogeneousFourPhiTerm s Q b c e 0 L k =
      watsonEndpointFourPhiTerm s Q b c e L k := by
  unfold watsonHomogeneousFourPhiTerm watsonEndpointFourPhiTerm
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]

/-- The finite Watson prefactor has no residual deformation at zero: both
moving q-Pochhammer products become one. -/
theorem watsonHomogeneousPrefactor_at_zero
    (s Q e : ℂ) (L : ℕ) :
    watsonHomogeneousPrefactor s Q e 0 L =
      Upstream.finiteQPoch (s * Q) Q L /
        Upstream.finiteQPoch (s * Q / e) Q L := by
  unfold watsonHomogeneousPrefactor
  simp [Upstream.finiteQPoch]

/-! ## Entry 3.4.2 specialization -/

/-- The centered `8phi7` endpoint is the generic explicit endpoint at the
exact Entry 3.4.2 parameters and natural index `k=toNat(N+j)`. -/
theorem centeredHomogeneousEightPhiTerm_at_zero
    (a q : ℂ) (N : ℕ) (j : ℤ) :
    centeredHomogeneousEightPhiTerm a q 0 N j =
      let Q := q ^ 2
      let S := a ^ 2 * Q
      watsonEndpointEightPhiTerm
        (S * Q⁻¹ ^ (2 * N)) Q
        ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
        ((-a * q) * Q⁻¹ ^ N) (2 * N)
        (Int.toNat ((N : ℤ) + j)) := by
  unfold centeredHomogeneousEightPhiTerm
  dsimp only
  rw [show centeredHomogeneousParameter q 0 N = 0 by
    simp [centeredHomogeneousParameter]]
  exact watsonHomogeneousEightPhiTerm_at_zero _ _ _ _ _ _ _

/-- The analogous exact endpoint formula for the centered `4phi3` term. -/
theorem centeredHomogeneousFourPhiTerm_at_zero
    (a q : ℂ) (N : ℕ) (j : ℤ) :
    centeredHomogeneousFourPhiTerm a q 0 N j =
      let Q := q ^ 2
      let S := a ^ 2 * Q
      watsonEndpointFourPhiTerm
        (S * Q⁻¹ ^ (2 * N)) Q
        ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
        ((-a * q) * Q⁻¹ ^ N) (2 * N)
        (Int.toNat ((N : ℤ) + j)) := by
  unfold centeredHomogeneousFourPhiTerm
  dsimp only
  rw [show centeredHomogeneousParameter q 0 N = 0 by
    simp [centeredHomogeneousParameter]]
  exact watsonHomogeneousFourPhiTerm_at_zero _ _ _ _ _ _ _

/-- Exact finite-product form of the Entry 3.4.2 prefactor at the homogeneous
endpoint.  This is the object whose radius limit will become the Bailey
infinite-product prefactor. -/
theorem centeredHomogeneousPrefactor_at_zero
    (a q : ℂ) (N : ℕ) :
    centeredHomogeneousPrefactor a q 0 N =
      let Q := q ^ 2
      let S := a ^ 2 * Q
      Upstream.finiteQPoch ((S * Q⁻¹ ^ (2 * N)) * Q) Q (2 * N) /
        Upstream.finiteQPoch
          ((S * Q⁻¹ ^ (2 * N)) * Q /
            ((-a * q) * Q⁻¹ ^ N)) Q (2 * N) := by
  unfold centeredHomogeneousPrefactor
  dsimp only
  rw [show centeredHomogeneousParameter q 0 N = 0 by
    simp [centeredHomogeneousParameter]]
  exact watsonHomogeneousPrefactor_at_zero _ _ _ _

/-! ## Radius-zero semantic regression checks -/

/-- At radius zero the sole centered coefficient has natural index zero, so
the explicit `8phi7` endpoint is exactly one.  This checks the orientation of
the Cauchy coordinate independently of any denominator cancellation. -/
@[simp] theorem centeredHomogeneousEightPhiTerm_zero_radius
    (a q : ℂ) (hV : 1 - a ^ 2 * q ^ 2 ≠ 0) :
    centeredHomogeneousEightPhiTerm a q 0 0 0 = 1 := by
  rw [centeredHomogeneousEightPhiTerm_at_zero]
  simp [watsonEndpointEightPhiTerm, Upstream.finiteQPoch, hV]

/-- The matching `4phi3` endpoint coefficient is also one. -/
@[simp] theorem centeredHomogeneousFourPhiTerm_zero_radius
    (a q : ℂ) :
    centeredHomogeneousFourPhiTerm a q 0 0 0 = 1 := by
  rw [centeredHomogeneousFourPhiTerm_at_zero]
  simp [watsonEndpointFourPhiTerm, Upstream.finiteQPoch]

/-- The length-zero finite Watson prefactor is one. -/
@[simp] theorem centeredHomogeneousPrefactor_zero_radius
    (a q : ℂ) :
    centeredHomogeneousPrefactor a q 0 0 = 1 := by
  rw [centeredHomogeneousPrefactor_at_zero]
  simp [Upstream.finiteQPoch]

/-- Consequently, both finite centered sums at radius zero reduce to their
single central coefficient. -/
@[simp] theorem finiteHomogeneousSums_zero_radius (a q : ℂ)
    (hV : 1 - a ^ 2 * q ^ 2 ≠ 0) :
    finiteHomogeneousEightPhiSum a q 0 0 = 1 ∧
      finiteHomogeneousFourPhiSum a q 0 0 = 1 := by
  simp [finiteHomogeneousEightPhiSum, finiteHomogeneousFourPhiSum, hV]

end RNotes.PartII.Chapter03.Entry_3_4_2


