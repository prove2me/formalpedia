-- Prove2me | Definitions.hex_c4.hex_46.Def_RNotes_PartII_Chapter03_Entry_3_4_2_ExactCentralCore
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_ExactCentralCore
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:35:49.490329+00:00
-- url     : https://prove2.me/theorems/c4465d5a-6818-578e-bdfd-53a7c684e09d
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_ExactCentralCore
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_ExactCentralCore` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_ExactCentralCore of the rnote repository at 10f18208.

import Definitions.hex_49.hex_29.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EventualRegularity
import Definitions.hex_06.hex_4f.Def_RNotes_PartII_Chapter03_Entry_3_4_2_EndpointSpecialization
import Definitions.hex_cc.hex_de.Def_RNotes_PartII_Chapter03_Entry_3_4_2_PrefactorLimit
import Definitions.hex_c2.hex_26.Def_RNotes_PartII_Chapter03_Entry_3_4_2_ProductTheta
import Definitions.hex_73.hex_c1.Def_RNotes_PartII_Chapter03_Entry_3_4_1_FinitePrefactor

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: exact central normalization

The endpoint Watson prefactor and both central coefficients are individually
singular as the Cauchy radius grows.  Their exact quotient is nevertheless
the finite scalar that relates the two centrally normalized sums.  Keeping
this quotient literal avoids the incorrect product block previously guessed
in `Entry_3_4_2_PrefactorCore.lean`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open RNotes.PartII.Chapter03.Entry_3_4_1
open Filter Topology

/-- The endpoint `8phi7` sum divided by its central coefficient. -/
noncomputable def normalizedEndpointEightSum342
    (a q : ℂ) (N : ℕ) : ℂ :=
  finiteHomogeneousEightPhiSum a q 0 N /
    centeredHomogeneousEightPhiTerm a q 0 N 0

/-- The endpoint `4phi3` sum divided by its central coefficient. -/
noncomputable def normalizedEndpointFourSum342
    (a q : ℂ) (N : ℕ) : ℂ :=
  finiteHomogeneousFourPhiSum a q 0 N /
    centeredHomogeneousFourPhiTerm a q 0 N 0

/-- The exact finite scalar left between the two central normalizations. -/
noncomputable def exactCentralCore342 (a q : ℂ) (N : ℕ) : ℂ :=
  centeredHomogeneousEightPhiTerm a q 0 N 0 /
    (centeredHomogeneousPrefactor a q 0 N *
      centeredHomogeneousFourPhiTerm a q 0 N 0)

/-- The endpoint Watson identity after dividing each finite sum by its own
central coefficient.  This is the exact replacement for the superseded
candidate normalization in `Entry_3_4_2_Capstone.lean`. -/
theorem normalizedEndpointFourSum342_eq_exactCentralCore342_mul
    {a q : ℂ} {N : ℕ}
    (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q)
    (hE : centeredHomogeneousEightPhiTerm a q 0 N 0 ≠ 0)
    (hF : centeredHomogeneousFourPhiTerm a q 0 N 0 ≠ 0)
    (hP : centeredHomogeneousPrefactor a q 0 N ≠ 0) :
    normalizedEndpointFourSum342 a q N =
      exactCentralCore342 a q N * normalizedEndpointEightSum342 a q N := by
  have hW := finiteWatsonHomogeneousIdentity_zero_of_products
    ha hq hqn hprod N
  unfold normalizedEndpointFourSum342 normalizedEndpointEightSum342
    exactCentralCore342
  rw [hW]
  field_simp [hE, hF, hP]

/-- In explicit endpoint coordinates, the exact core is the central
`8phi7` coefficient divided by the Watson prefactor and central `4phi3`
coefficient. -/
theorem exactCentralCore342_eq_entryEndpoint
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    exactCentralCore342 a q N =
      entryEndpointEightPhiTerm a q N N /
        (centeredHomogeneousPrefactor a q 0 N *
          entryEndpointFourPhiTerm a q N N) := by
  unfold exactCentralCore342
  rw [centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq,
    centeredHomogeneousFourPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq]
  congr 2

/-- At radius zero the normalized `8phi7` sum is its single central term. -/
@[simp] theorem normalizedEndpointEightSum342_zero
    (a q : ℂ) (hV : 1 - a ^ 2 * q ^ 2 ≠ 0) :
    normalizedEndpointEightSum342 a q 0 = 1 := by
  unfold normalizedEndpointEightSum342
  rw [(finiteHomogeneousSums_zero_radius a q hV).1,
    centeredHomogeneousEightPhiTerm_zero_radius a q hV]
  norm_num

/-- At radius zero the normalized `4phi3` sum is also one. -/
@[simp] theorem normalizedEndpointFourSum342_zero (a q : ℂ) :
    normalizedEndpointFourSum342 a q 0 = 1 := by
  simp [normalizedEndpointFourSum342, finiteHomogeneousFourPhiSum]

/-- The exact central core starts at one. -/
@[simp] theorem exactCentralCore342_zero
    (a q : ℂ) (hV : 1 - a ^ 2 * q ^ 2 ≠ 0) :
    exactCentralCore342 a q 0 = 1 := by
  unfold exactCentralCore342
  rw [centeredHomogeneousEightPhiTerm_zero_radius a q hV,
    centeredHomogeneousFourPhiTerm_zero_radius a q,
    centeredHomogeneousPrefactor_zero_radius a q]
  norm_num

/-! ## Audited closed product and its limit -/

/-- The central quotient after cancelling only the factors common to the
endpoint `8phi7`, endpoint `4phi3`, and Watson prefactor.  All products still
carrying a negative radius remain unreversed. -/
noncomputable def centralCoreUnsplit342
    (a q : ℂ) (M : ℕ) : ℂ :=
  let Q := q ^ 2
  let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * M)
  let b := (a * Q) * Q⁻¹ ^ M
  let c := (a * q) * Q⁻¹ ^ M
  let e := (-a * q) * Q⁻¹ ^ M
  ((1 - s * Q ^ (2 * M)) / (1 - s)) *
    ((-q) ^ M * Q ^ Nat.choose M 2) *
    (Upstream.finiteQPoch s Q M *
      Upstream.finiteQPoch b Q M *
      Upstream.finiteQPoch c Q M *
      Upstream.finiteQPoch (s * Q / e) Q (2 * M)) /
    (Upstream.finiteQPoch (e * Q) Q M *
      Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q M *
      Upstream.finiteQPoch q Q M *
      Upstream.finiteQPoch (s * Q) Q (2 * M))

/-- The precise regular locus used by the finite central cancellation and the
later quotient of reflected products.  The theorem is intentionally generic:
singular specializations can subsequently be recovered by a separate
polynomial or analytic-continuation argument. -/
def CentralCoreFiniteAdmissible342 (a q : ℂ) (M : ℕ) : Prop :=
  let Q := q ^ 2
  let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * M)
  let b := (a * Q) * Q⁻¹ ^ M
  let c := (a * q) * Q⁻¹ ^ M
  let e := (-a * q) * Q⁻¹ ^ M
  1 - s ≠ 0 ∧
  Upstream.finiteQPoch Q Q M ≠ 0 ∧
  Upstream.finiteQPoch b Q M ≠ 0 ∧
  Upstream.finiteQPoch (c * Q) Q M ≠ 0 ∧
  Upstream.finiteQPoch (e * Q) Q M ≠ 0 ∧
  Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q M ≠ 0 ∧
  Upstream.finiteQPoch (Q⁻¹ ^ (2 * M)) Q M ≠ 0 ∧
  Upstream.finiteQPoch e Q M ≠ 0 ∧
  Upstream.finiteQPoch q Q M ≠ 0 ∧
  Upstream.finiteQPoch (s * Q) Q (2 * M) ≠ 0 ∧
  Upstream.finiteQPoch (s * Q / e) Q (2 * M) ≠ 0 ∧
  Upstream.finiteQPoch (Q ^ (M - 1) / a ^ 2) Q M ≠ 0 ∧
  Upstream.finiteQPoch (1 / (a ^ 2 * Q)) Q M ≠ 0 ∧
  1 - Q ^ (2 * M - 1) / a ^ 2 ≠ 0

/-- A nonzero infinite product controls every finite block beginning at a
nonnegative shift. -/
private theorem finiteQPoch_shift_ne_zero342
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (R K : ℕ) :
    Upstream.finiteQPoch (x * Q ^ R) Q K ≠ 0 := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    x Q hQ (R + K)
  have hall : Upstream.finiteQPoch x Q (R + K) ≠ 0 := by
    intro hzero
    apply hinfinity
    rw [hsplit, hzero, zero_mul]
  rw [finiteQPoch_add x Q R K] at hall
  exact (mul_ne_zero_iff.mp hall).2

/- The two-sided Watson product package supplies every denominator needed
by the exact central quotient at a positive radius. -/
set_option maxHeartbeats 300000 in
theorem centralCoreFiniteAdmissible342_of_products_succ
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    CentralCoreFiniteAdmissible342 a q (N + 1) := by
  let Q : ℂ := q ^ 2
  let M : ℕ := N + 1
  let S : ℂ := a ^ 2 * Q
  let s : ℂ := S * Q⁻¹ ^ (2 * M)
  let b : ℂ := (a * Q) * Q⁻¹ ^ M
  let c : ℂ := (a * q) * Q⁻¹ ^ M
  let e : ℂ := (-a * q) * Q⁻¹ ^ M
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp only [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hSback : qPochhammerInfinity (Q / S) Q ≠ 0 := by
    convert hprod.S_backward using 1 <;> (try rfl) <;> dsimp only [S, Q]
    field_simp [ha, hq]
  have hAQback : qPochhammerInfinity (Q / (a * Q)) Q ≠ 0 := by
    convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have haqQback : qPochhammerInfinity (Q / (a * q * Q)) Q ≠ 0 := by
    convert hprod.aqQ_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have hnegAqQback : qPochhammerInfinity (Q / (-a * q * Q)) Q ≠ 0 := by
    convert hprod.negAqQ_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have hSQback : qPochhammerInfinity (Q / (a ^ 2 * Q ^ 2)) Q ≠ 0 := by
    convert hprod.SQ_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have hnegAqback : qPochhammerInfinity (Q / (-a * q)) Q ≠ 0 := by
    convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp only [Q]
    field_simp [ha, hq]
  have h₁ : 1 - s ≠ 0 := by
    have hc := finiteQPoch_centered_ne_zero S Q hQ0 hQ
      hprod.S_forward hSback (2 * M) 1
    rw [Upstream.finiteQPoch_succ] at hc
    simpa only [Upstream.finiteQPoch_zero, one_mul, pow_zero, mul_one, s] using hc
  have h₂ : Upstream.finiteQPoch Q Q M ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ M
  have h₃ : Upstream.finiteQPoch b Q M ≠ 0 := by
    exact finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
      hprod.aQ_forward hAQback M M
  have h₄ : Upstream.finiteQPoch (c * Q) Q M ≠ 0 := by
    have hcQ := finiteQPoch_centered_ne_zero (a * q * Q) Q hQ0 hQ
      hprod.aqQ_forward haqQback M M
    convert hcQ using 1 <;> (try rfl) <;> dsimp only [c] <;> ring
  have h₅ : Upstream.finiteQPoch (e * Q) Q M ≠ 0 := by
    have heQ := finiteQPoch_centered_ne_zero (-a * q * Q) Q hQ0 hQ
      hprod.negAqQ_forward hnegAqQback M M
    convert heQ using 1 <;> (try rfl) <;> dsimp only [e] <;> ring
  have h₆ : Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q M ≠ 0 := by
    have hc := finiteQPoch_centered_ne_zero (a ^ 2 * Q ^ 2) Q hQ0 hQ
      hprod.SQ_forward hSQback 0 M
    simpa using hc
  have hpownorm : ‖Q ^ (M + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htailQ : Upstream.finiteQPoch (Q ^ (M + 1)) Q M ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (Q ^ (M + 1)) Q hpownorm hQ M
  have h₇ : Upstream.finiteQPoch (Q⁻¹ ^ (2 * M)) Q M ≠ 0 := by
    have hrev := finiteQPoch_reverse_double_radius 1 Q M one_ne_zero hQ0
    simp only [one_mul, div_one] at hrev
    rw [hrev]
    exact mul_ne_zero
      (mul_ne_zero
        (pow_ne_zero M (neg_ne_zero.mpr
          (pow_ne_zero M (inv_ne_zero hQ0))))
        (pow_ne_zero _ (inv_ne_zero hQ0)))
      (by simpa using htailQ)
  have h₈ : Upstream.finiteQPoch e Q M ≠ 0 := by
    exact finiteQPoch_centered_ne_zero (-a * q) Q hQ0 hQ
      hprod.negAq_forward hnegAqback M M
  have h₉ : Upstream.finiteQPoch q Q M ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hqn hQ M
  have h₁₀ : Upstream.finiteQPoch (s * Q) Q (2 * M) ≠ 0 := by
    have hc := finiteQPoch_centered_ne_zero (a ^ 2 * Q ^ 2) Q hQ0 hQ
      hprod.SQ_forward hSQback (2 * M) (2 * M)
    convert hc using 1 <;> (try rfl) <;> dsimp only [s, S] <;> ring
  have h₁₁ : Upstream.finiteQPoch (s * Q / e) Q (2 * M) ≠ 0 := by
    have hc := finiteQPoch_centered_ne_zero (-a * q * Q) Q hQ0 hQ
      hprod.negAqQ_forward hnegAqQback M (2 * M)
    have hparam : s * Q / e = (-a * q * Q) * Q⁻¹ ^ M := by
      dsimp only [s, e, S, Q]
      rw [show 2 * M = M + M by omega, pow_add]
      field_simp [ha, hq]
    rwa [hparam]
  have h₁₂ : Upstream.finiteQPoch (Q ^ (M - 1) / a ^ 2) Q M ≠ 0 := by
    have hc := finiteQPoch_shift_ne_zero342 (1 / a ^ 2) Q hQ
      hprod.S_backward N M
    convert hc using 1 <;> (try rfl) <;> dsimp only [M, Q]
    · rw [Nat.add_sub_cancel]
      ring
  have h₁₃ : Upstream.finiteQPoch (1 / (a ^ 2 * Q)) Q M ≠ 0 := by
    have hc := finiteQPoch_shift_ne_zero342
      (1 / (a ^ 2 * Q)) Q hQ hprod.SQ_backward 0 M
    simpa only [pow_zero, mul_one] using hc
  have h₁₄ : 1 - Q ^ (2 * M - 1) / a ^ 2 ≠ 0 := by
    have hc := finiteQPoch_shift_ne_zero342 (1 / a ^ 2) Q hQ
      hprod.S_backward (2 * N + 1) 1
    rw [Upstream.finiteQPoch_succ] at hc
    have hc' : 1 - (1 / a ^ 2) * Q ^ (2 * N + 1) ≠ 0 := by
      simpa only [Upstream.finiteQPoch_zero, one_mul, pow_zero, mul_one] using hc
    rw [show 2 * M - 1 = 2 * N + 1 by dsimp only [M]; omega]
    convert hc' using 1 <;> (try rfl) <;> ring
  simpa only [CentralCoreFiniteAdmissible342, Q, M, S, s, b, c, e] using
    And.intro h₁ (And.intro h₂ (And.intro h₃ (And.intro h₄
      (And.intro h₅ (And.intro h₆ (And.intro h₇ (And.intro h₈
        (And.intro h₉ (And.intro h₁₀ (And.intro h₁₁
          (And.intro h₁₂ (And.intro h₁₃ h₁₄))))))))))))

/-- Small field identity used to keep q-Pochhammer products opaque during the
central cancellation. -/
private theorem centralCore_cancel_atoms
    (V Ps Pb Pc T Pe PR PQ PcQ PeQ PA U PsQ PsQe Pq Z S : ℂ)
    (hPb : Pb ≠ 0) (hPR : PR ≠ 0) (hPe : Pe ≠ 0)
    (hPQ : PQ ≠ 0) (hPcQ : PcQ ≠ 0) (hPeQ : PeQ ≠ 0)
    (hPA : PA ≠ 0) (hPsQ : PsQ ≠ 0) (hPsQe : PsQe ≠ 0)
    (hPq : Pq ≠ 0) (hZ : Z ≠ 0) (hscalar : T * U = S * Z) :
    (V * ((Ps * Pb * Pc * T * Pe * PR) /
          (PQ * Pb * PcQ * PeQ * PA)) * U) /
        ((PsQ / PsQe) * (((PR * Pe * Pq) / (PQ * Pb * PcQ)) * Z)) =
      V * S * (Ps * Pb * Pc * PsQe) / (PeQ * PA * Pq * PsQ) := by
  field_simp [hPb, hPR, hPe, hPQ, hPcQ, hPeQ, hPA, hPsQ, hPsQe,
    hPq, hZ]
  calc
    V * Ps * Pc * T * U = V * Ps * Pc * (T * U) := by ring
    _ = V * Ps * Pc * (S * Z) := by rw [hscalar]
    _ = V * Ps * Pc * Z * S := by ring

/-- Scalar balance left by the seven finite reversals in the exact central
core. -/
private theorem centralCore_reversal_scalar_balance
    (a q : ℂ) (M : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let R := Q⁻¹ ^ (M * (M + 1) / 2)
    (-q) ^ M * Q ^ Nat.choose M 2 *
        ((-(a ^ 2 * Q * Q⁻¹ ^ M)) ^ M * R) *
        ((-a * Q) ^ M * R) *
        ((-a * q) ^ M * R) *
        ((a * q ^ 3) ^ M * R) =
      Q⁻¹ ^ (2 * M) *
        ((a * q * Q) ^ M * R) *
        ((-(a ^ 2 * Q ^ 2 * Q⁻¹ ^ M)) ^ M * R) *
        ((-a ^ 2 * Q ^ 2) ^ M * R) := by
  dsimp only
  rw [Nat.choose_two_right]
  have hdiv : 2 ∣ M * (M + 1) :=
    even_iff_two_dvd.mp (Nat.even_mul_succ_self M)
  have htri : 2 * (M * (M + 1) / 2) = M * (M + 1) :=
    Nat.mul_div_cancel' hdiv
  have hsign2 : (-1 : ℂ) ^ (2 * M) = 1 := by
    rw [pow_mul]
    norm_num
  have hdivPrev : 2 ∣ M * (M - 1) :=
    even_iff_two_dvd.mp (Nat.even_mul_pred_self M)
  have hprev : M * (M - 1) / 2 * 2 = M * (M - 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' hdivPrev
  have htri' : (M + M ^ 2) / 2 * 2 = M * (M + 1) := by
    rw [show M + M ^ 2 = M * (M + 1) by ring, Nat.mul_comm]
    exact Nat.mul_div_cancel' hdiv
  have hsign4 : (-1 : ℂ) ^ (M * 4) = 1 := by
    rw [show M * 4 = 4 * M by omega, pow_mul]
    norm_num
  have hsign2' : (-1 : ℂ) ^ (M * 2) = 1 := by
    rw [show M * 2 = 2 * M by omega, hsign2]
  field_simp [ha, hq]
  ring_nf
  simp only [inv_pow]
  field_simp [ha, hq]
  rw [hprev, htri', hsign4, hsign2']
  simp only [mul_one, one_mul]
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  cases M with
  | zero => norm_num
  | succ n => simp only [Nat.succ_sub_one]; ring

/-- The remaining very-well-poised scalar after the reversal balance, stated
at positive radius `M=N+1`. -/
private theorem centralCore_vwp_scalar_succ
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hs : 1 - (a ^ 2 * (q ^ 2)) *
      (q ^ 2)⁻¹ ^ (2 * (N + 1)) ≠ 0)
    (ht : 1 - (q ^ 2) ^ (2 * N + 1) / a ^ 2 ≠ 0) :
    let Q := q ^ 2
    let M := N + 1
    let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * M)
    ((1 - s * Q ^ (2 * M)) / (1 - s)) * Q⁻¹ ^ (2 * M) =
      -(1 - a ^ 2 * Q) /
        (a ^ 2 * Q * (1 - Q ^ (2 * N + 1) / a ^ 2)) := by
  dsimp only
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hc : (q ^ 2)⁻¹ ^ (2 * (N + 1)) *
      (q ^ 2) ^ (2 * (N + 1)) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hQ)]
  have hs' : 1 - a ^ 2 * (q ^ 2) *
      ((q ^ 2) ^ (2 * (N + 1)))⁻¹ ≠ 0 := by
    simpa only [inv_pow] using hs
  rw [inv_pow]
  field_simp [ha, hq, hs', ht]
  rw [show (q ^ 2) ^ (2 * (N + 1)) - a ^ 2 * q ^ 2 =
      -(q ^ 2) * (a ^ 2 - (q ^ 2) ^ (2 * N + 1)) by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, pow_succ]
        ring,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp [hq]

/-- Opaque-product cancellation after all seven central reversals. -/
private theorem centralCore_reverse_cancel_atoms
    (V S ps pb pc sx se sd₁ sd₂ K A B C D E PA Pq F G : ℂ)
    (hse : se ≠ 0) (hsd₁ : sd₁ ≠ 0) (hsd₂ : sd₂ ≠ 0)
    (hE : E ≠ 0) (hPA : PA ≠ 0) (hPq : Pq ≠ 0)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (hscalar : V * S * ps * pb * pc * sx = K * se * sd₁ * sd₂) :
    V * S *
        ((ps * A) * (pb * B) * (pc * C) * ((sx * E) * D)) /
        ((se * E) * PA * Pq * ((sd₁ * F) * (sd₂ * G))) =
      K * (A * B * C * D) / (PA * Pq * F * G) := by
  field_simp [hse, hsd₁, hsd₂, hE, hPA, hPq, hF, hG]
  calc
    V * S * ps * A * pb * B * pc * C * sx * D =
        (V * S * ps * pb * pc * sx) * (A * B * C * D) := by ring
    _ = (K * se * sd₁ * sd₂) * (A * B * C * D) := by rw [hscalar]
    _ = A * B * C * D * se * sd₁ * sd₂ * K := by ring

/-! ### The seven concrete finite reversals -/

private theorem centralCore_reverse_s
    (a q : ℂ) (M : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    Upstream.finiteQPoch ((a ^ 2 * Q) * Q⁻¹ ^ (2 * M)) Q M =
      (-(a ^ 2 * Q * Q⁻¹ ^ M)) ^ M *
        Q⁻¹ ^ (M * (M + 1) / 2) *
        Upstream.finiteQPoch (Q ^ M / a ^ 2) Q M := by
  dsimp only
  have hreflect : (q ^ 2) ^ (M + 1) / (a ^ 2 * (q ^ 2)) =
      (q ^ 2) ^ M / a ^ 2 := by
    field_simp [ha, hq]
    rw [pow_succ']
  rw [finiteQPoch_reverse_double_radius (a ^ 2 * (q ^ 2)) (q ^ 2) M
    (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hq))
    (pow_ne_zero 2 hq), hreflect]

private theorem centralCore_reverse_b
    (a q : ℂ) (M : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ M) Q M =
      (-a * Q) ^ M * Q⁻¹ ^ (M * (M + 1) / 2) *
        Upstream.finiteQPoch (1 / a) Q M := by
  dsimp only
  have hreflect : q ^ 2 / (a * q ^ 2) = 1 / a := by
    field_simp [ha, hq]
  rw [finiteQPoch_reverse (a * (q ^ 2)) (q ^ 2)
    (mul_ne_zero ha (pow_ne_zero 2 hq)) (pow_ne_zero 2 hq) M,
    hreflect]
  ring_nf

private theorem centralCore_reverse_c
    (a q : ℂ) (M : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ M) Q M =
      (-a * q) ^ M * Q⁻¹ ^ (M * (M + 1) / 2) *
        Upstream.finiteQPoch (q / a) Q M := by
  dsimp only
  have hreflect : q ^ 2 / (a * q) = q / a := by
    field_simp [ha, hq]
  rw [finiteQPoch_reverse (a * q) (q ^ 2) (mul_ne_zero ha hq)
    (pow_ne_zero 2 hq) M, hreflect]
  ring_nf

private theorem centralCore_reverse_eQ
    (a q : ℂ) (M : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    Upstream.finiteQPoch (((-a * q) * Q⁻¹ ^ M) * Q) Q M =
      (a * q * Q) ^ M * Q⁻¹ ^ (M * (M + 1) / 2) *
        Upstream.finiteQPoch (-1 / (a * q)) Q M := by
  dsimp only
  have hparam : (-a * q) * (q ^ 2)⁻¹ ^ M * (q ^ 2) =
      (-a * q * (q ^ 2)) * (q ^ 2)⁻¹ ^ M := by ring
  have hreflect : q ^ 2 / (-a * q * q ^ 2) = -1 / (a * q) := by
    field_simp [ha, hq]
  rw [hparam, finiteQPoch_reverse (-a * q * (q ^ 2)) (q ^ 2)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq) (pow_ne_zero 2 hq))
    (pow_ne_zero 2 hq) M, hreflect]
  ring_nf

/-- Split the `sQ/e` block at its center, reverse the negative-radius half,
and expose the common reflected product that later cancels against `eQ`. -/
private theorem centralCore_reverse_sQ_div_e
    (a q : ℂ) (M : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let R := Q⁻¹ ^ (M * (M + 1) / 2)
    Upstream.finiteQPoch
        (((a ^ 2 * Q) * Q⁻¹ ^ (2 * M)) * Q /
          ((-a * q) * Q⁻¹ ^ M)) Q (2 * M) =
      (((a * q ^ 3) ^ M * R) *
          Upstream.finiteQPoch (-1 / (a * q)) Q M) *
        Upstream.finiteQPoch (-a * q ^ 3) Q M := by
  dsimp only
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hQM : (q ^ 2)⁻¹ ^ M ≠ 0 := pow_ne_zero M (inv_ne_zero hQ)
  have hinput :
      (a ^ 2 * q ^ 2 * (q ^ 2)⁻¹ ^ (2 * M) * q ^ 2) /
          (-a * q * (q ^ 2)⁻¹ ^ M) =
        (-a * q ^ 3) * (q ^ 2)⁻¹ ^ M := by
    rw [show 2 * M = M + M by omega, pow_add]
    field_simp [ha, hq, hQM]
  have hshift :
      ((-a * q ^ 3) * (q ^ 2)⁻¹ ^ M) * (q ^ 2) ^ M =
        -a * q ^ 3 := by
    rw [show (-a * q ^ 3) * (q ^ 2)⁻¹ ^ M * (q ^ 2) ^ M =
        (-a * q ^ 3) * ((q ^ 2)⁻¹ ^ M * (q ^ 2) ^ M) by ring,
      ← mul_pow, inv_mul_cancel₀ hQ, one_pow, mul_one]
  have hreflect : q ^ 2 / (-a * q ^ 3) = -1 / (a * q) := by
    field_simp [ha, hq]
  rw [hinput, show 2 * M = M + M by omega,
    finiteQPoch_add, hshift,
    finiteQPoch_reverse (-a * q ^ 3) (q ^ 2)
      (mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero 3 hq)) hQ M,
    hreflect]
  ring_nf

/-- Split the `sQ` denominator at the center and reverse both halves.  The
positive-radius form is stated at `M=N+1`, exactly where the first reflected
parameter is `Q^N/a²`. -/
private theorem centralCore_reverse_sQ_succ
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    let Q := q ^ 2
    let M := N + 1
    let R := Q⁻¹ ^ (M * (M + 1) / 2)
    Upstream.finiteQPoch
        (((a ^ 2 * Q) * Q⁻¹ ^ (2 * M)) * Q) Q (2 * M) =
      (((-(a ^ 2 * Q ^ 2 * Q⁻¹ ^ M)) ^ M * R) *
          Upstream.finiteQPoch (Q ^ N / a ^ 2) Q M) *
        (((-a ^ 2 * Q ^ 2) ^ M * R) *
          Upstream.finiteQPoch (1 / (a ^ 2 * Q)) Q M) := by
  dsimp only
  have hQ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hy : a ^ 2 * (q ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hQ)
  have hc : (q ^ 2)⁻¹ ^ (N + 1) * (q ^ 2) ^ (N + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hQ, one_pow]
  have hinput :
      (a ^ 2 * q ^ 2 * (q ^ 2)⁻¹ ^ (2 * (N + 1))) * q ^ 2 =
        (a ^ 2 * (q ^ 2) ^ 2) * (q ^ 2)⁻¹ ^ (2 * (N + 1)) := by
    ring
  have hshift :
      (a ^ 2 * (q ^ 2) ^ 2 *
          (q ^ 2)⁻¹ ^ ((N + 1) + (N + 1))) *
          (q ^ 2) ^ (N + 1) =
        (a ^ 2 * (q ^ 2) ^ 2) * (q ^ 2)⁻¹ ^ (N + 1) := by
    rw [pow_add]
    calc
      a ^ 2 * (q ^ 2) ^ 2 *
            ((q ^ 2)⁻¹ ^ (N + 1) * (q ^ 2)⁻¹ ^ (N + 1)) *
          (q ^ 2) ^ (N + 1) =
          (a ^ 2 * (q ^ 2) ^ 2) * (q ^ 2)⁻¹ ^ (N + 1) *
            ((q ^ 2)⁻¹ ^ (N + 1) * (q ^ 2) ^ (N + 1)) := by ring
      _ = (a ^ 2 * (q ^ 2) ^ 2) * (q ^ 2)⁻¹ ^ (N + 1) := by
        rw [hc, mul_one]
  have hreflect₀ :
      (q ^ 2) ^ ((N + 1) + 1) / (a ^ 2 * (q ^ 2) ^ 2) =
        (q ^ 2) ^ N / a ^ 2 := by
    field_simp [ha, hq]
    rw [show N + 1 + 1 = N + 2 by omega, pow_add]
    norm_num
    ring
  have hreflect₁ :
      q ^ 2 / (a ^ 2 * (q ^ 2) ^ 2) = 1 / (a ^ 2 * q ^ 2) := by
    field_simp [ha, hq]
  rw [hinput, show 2 * (N + 1) = (N + 1) + (N + 1) by omega,
    finiteQPoch_add, hshift]
  rw [← show 2 * (N + 1) = (N + 1) + (N + 1) by omega]
  rw [finiteQPoch_reverse_double_radius
      (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) (N + 1) hy hQ,
    finiteQPoch_reverse (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) hy hQ (N + 1),
    hreflect₀, hreflect₁]
  ring_nf

/- Direct cancellation of the three exact central endpoint objects.  This
lemma contains no reversal and hence provides a compact audit point for the
Watson-coordinate bookkeeping. -/
set_option maxHeartbeats 300000 in
theorem exactCentralCore342_eq_unsplit
    {a q : ℂ} {M : ℕ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hreg : CentralCoreFiniteAdmissible342 a q M) :
    exactCentralCore342 a q M = centralCoreUnsplit342 a q M := by
  rw [exactCentralCore342_eq_entryEndpoint a q M ha hq,
    entryEndpointFourPhiTerm_eq_reduced a q M M ha hq,
    centeredHomogeneousPrefactor_at_zero]
  simp only [CentralCoreFiniteAdmissible342] at hreg
  rcases hreg with
    ⟨hs, hQQ, hb, hcQ, heQ, hA2, hR, he, hqP, hsQ, hsQe,
      htail₀, htail₁, hscalar⟩
  let Q : ℂ := q ^ 2
  let s : ℂ := (a ^ 2 * Q) * Q⁻¹ ^ (2 * M)
  let b : ℂ := (a * Q) * Q⁻¹ ^ M
  let c : ℂ := (a * q) * Q⁻¹ ^ M
  let e : ℂ := (-a * q) * Q⁻¹ ^ M
  let V : ℂ := (1 - s * Q ^ (2 * M)) / (1 - s)
  let Ps : ℂ := Upstream.finiteQPoch s Q M
  let Pb : ℂ := Upstream.finiteQPoch b Q M
  let Pc : ℂ := Upstream.finiteQPoch c Q M
  let T : ℂ := (-1 : ℂ) ^ M * Q ^ Nat.choose M 2
  let Pe : ℂ := Upstream.finiteQPoch e Q M
  let PR : ℂ := Upstream.finiteQPoch (Q⁻¹ ^ (2 * M)) Q M
  let PQ : ℂ := Upstream.finiteQPoch Q Q M
  let PcQ : ℂ := Upstream.finiteQPoch (c * Q) Q M
  let PeQ : ℂ := Upstream.finiteQPoch (e * Q) Q M
  let PA : ℂ := Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q M
  let U : ℂ := (-a * Q ^ (M + 2)) ^ M
  let PsQ : ℂ := Upstream.finiteQPoch (s * Q) Q (2 * M)
  let PsQe : ℂ := Upstream.finiteQPoch (s * Q / e) Q (2 * M)
  let Pq : ℂ := Upstream.finiteQPoch q Q M
  let Z : ℂ := (-a / q * Q ^ (M + 2)) ^ M
  let S : ℂ := (-q) ^ M * Q ^ Nat.choose M 2
  have hPb : Pb ≠ 0 := by simpa only [Pb, b, Q] using hb
  have hPR : PR ≠ 0 := by simpa only [PR, Q] using hR
  have hPe : Pe ≠ 0 := by simpa only [Pe, e, Q] using he
  have hPQ : PQ ≠ 0 := by simpa only [PQ, Q] using hQQ
  have hPcQ : PcQ ≠ 0 := by simpa only [PcQ, c, Q] using hcQ
  have hPeQ : PeQ ≠ 0 := by simpa only [PeQ, e, Q] using heQ
  have hPA : PA ≠ 0 := by simpa only [PA, Q] using hA2
  have hPsQ : PsQ ≠ 0 := by simpa only [PsQ, s, Q] using hsQ
  have hPsQe : PsQe ≠ 0 := by simpa only [PsQe, s, e, Q] using hsQe
  have hPq : Pq ≠ 0 := by simpa only [Pq, Q] using hqP
  have hZ : Z ≠ 0 := by
    dsimp only [Z, Q]
    exact pow_ne_zero M (mul_ne_zero
      (div_ne_zero (neg_ne_zero.mpr ha) hq)
      (pow_ne_zero (M + 2) (pow_ne_zero 2 hq)))
  have hscale : T * U = S * Z := by
    dsimp only [T, U, S, Z, Q]
    field_simp [ha, hq]
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hq]
  have hcancel := centralCore_cancel_atoms V Ps Pb Pc T Pe PR PQ PcQ PeQ
    PA U PsQ PsQe Pq Z S hPb hPR hPe hPQ hPcQ hPeQ hPA hPsQ hPsQe
    hPq hZ hscale
  simpa only [V, Ps, Pb, Pc, T, Pe, PR, PQ, PcQ, PeQ, PA, U, PsQ,
    PsQe, Pq, Z, S, s, b, c, e, Q, entryEndpointEightPhiTerm,
    entryEndpointFourReducedTerm, centralCoreUnsplit342,
    Upstream.finiteQPochhammer,
    RNotesQseries.qPoch_q_eq_qPochhammer] using hcancel

/-- The positive-radius closed product obtained by splitting the two
length-`2(N+1)` products and reversing every negative-radius block.  The
identity with `exactCentralCore342 a q (N+1)` is the next finite algebra
lemma; this definition isolates its already numerically audited target. -/
noncomputable def centralCoreClosed342Succ
    (a q : ℂ) (N : ℕ) : ℂ :=
  let Q := q ^ 2
  (-(1 - a ^ 2 * Q) /
      (a ^ 2 * Q * (1 - Q ^ (2 * N + 1) / a ^ 2))) *
    (Upstream.finiteQPoch (Q ^ (N + 1) / a ^ 2) Q (N + 1) *
      Upstream.finiteQPoch (1 / a) Q (N + 1) *
      Upstream.finiteQPoch (q / a) Q (N + 1) *
      Upstream.finiteQPoch (-a * q ^ 3) Q (N + 1)) /
    (Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q (N + 1) *
      Upstream.finiteQPoch q Q (N + 1) *
      Upstream.finiteQPoch (Q ^ N / a ^ 2) Q (N + 1) *
      Upstream.finiteQPoch (1 / (a ^ 2 * Q)) Q (N + 1))

/- On the regular locus, the exact negative-radius central quotient is the
audited positive-radius finite product. -/
set_option maxHeartbeats 300000 in
theorem centralCoreUnsplit342_eq_closed342Succ
    {a q : ℂ} {N : ℕ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hreg : CentralCoreFiniteAdmissible342 a q (N + 1)) :
    centralCoreUnsplit342 a q (N + 1) =
      centralCoreClosed342Succ a q N := by
  simp only [CentralCoreFiniteAdmissible342] at hreg
  rcases hreg with
    ⟨hs, hQQ, hb, hcQ, heQ, hA2, hR0, he, hqP, hsQ, hsQe,
      htail₀, htail₁, htailScalar⟩
  let Q : ℂ := q ^ 2
  let M : ℕ := N + 1
  let s : ℂ := (a ^ 2 * Q) * Q⁻¹ ^ (2 * M)
  let e : ℂ := (-a * q) * Q⁻¹ ^ M
  let R : ℂ := Q⁻¹ ^ (M * (M + 1) / 2)
  let V : ℂ := (1 - s * Q ^ (2 * M)) / (1 - s)
  let S : ℂ := (-q) ^ M * Q ^ Nat.choose M 2
  let ps : ℂ := (-(a ^ 2 * Q * Q⁻¹ ^ M)) ^ M * R
  let pb : ℂ := (-a * Q) ^ M * R
  let pc : ℂ := (-a * q) ^ M * R
  let sx : ℂ := (a * q ^ 3) ^ M * R
  let se : ℂ := (a * q * Q) ^ M * R
  let sd₁ : ℂ := (-(a ^ 2 * Q ^ 2 * Q⁻¹ ^ M)) ^ M * R
  let sd₂ : ℂ := (-a ^ 2 * Q ^ 2) ^ M * R
  let K : ℂ := -(1 - a ^ 2 * Q) /
    (a ^ 2 * Q * (1 - Q ^ (2 * N + 1) / a ^ 2))
  let A : ℂ := Upstream.finiteQPoch (Q ^ M / a ^ 2) Q M
  let B : ℂ := Upstream.finiteQPoch (1 / a) Q M
  let C : ℂ := Upstream.finiteQPoch (q / a) Q M
  let D : ℂ := Upstream.finiteQPoch (-a * q ^ 3) Q M
  let E : ℂ := Upstream.finiteQPoch (-1 / (a * q)) Q M
  let PA : ℂ := Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q M
  let Pq : ℂ := Upstream.finiteQPoch q Q M
  let F : ℂ := Upstream.finiteQPoch (Q ^ N / a ^ 2) Q M
  let G : ℂ := Upstream.finiteQPoch (1 / (a ^ 2 * Q)) Q M
  have hrs := centralCore_reverse_s a q M ha hq
  have hrb := centralCore_reverse_b a q M ha hq
  have hrc := centralCore_reverse_c a q M ha hq
  have hre := centralCore_reverse_eQ a q M ha hq
  have hrx := centralCore_reverse_sQ_div_e a q M ha hq
  have hrd := centralCore_reverse_sQ_succ a q N ha hq
  have hse : se ≠ 0 := by
    dsimp only [se, R, Q]
    exact mul_ne_zero
      (pow_ne_zero M (mul_ne_zero (mul_ne_zero ha hq) (pow_ne_zero 2 hq)))
      (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hq)))
  have hsd₁ : sd₁ ≠ 0 := by
    dsimp only [sd₁, R, Q]
    exact mul_ne_zero
      (pow_ne_zero M (neg_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (pow_ne_zero 2 hq)))
        (pow_ne_zero M (inv_ne_zero (pow_ne_zero 2 hq))))))
      (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hq)))
  have hsd₂ : sd₂ ≠ 0 := by
    dsimp only [sd₂, R, Q]
    exact mul_ne_zero
      (pow_ne_zero M (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha))
        (pow_ne_zero 2 (pow_ne_zero 2 hq))))
      (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hq)))
  have hPeQ : Upstream.finiteQPoch (e * Q) Q M ≠ 0 := by
    simpa only [e, Q, M] using heQ
  have hre' : Upstream.finiteQPoch (e * Q) Q M = se * E := by
    simpa only [e, se, E, R, Q, M] using hre
  have hEprod : se * E ≠ 0 := by rwa [← hre']
  have hE : E ≠ 0 := (mul_ne_zero_iff.mp hEprod).2
  have hPA : PA ≠ 0 := by simpa only [PA, Q, M] using hA2
  have hPq : Pq ≠ 0 := by simpa only [Pq, Q, M] using hqP
  have hF : F ≠ 0 := by
    simpa only [F, Q, M, Nat.add_sub_cancel] using htail₀
  have hG : G ≠ 0 := by simpa only [G, Q, M] using htail₁
  have hbalance : S * ps * pb * pc * sx =
      Q⁻¹ ^ (2 * M) * se * sd₁ * sd₂ := by
    simpa only [S, ps, pb, pc, sx, se, sd₁, sd₂, R, Q, M] using
      centralCore_reversal_scalar_balance a q M ha hq
  have hvwp : V * Q⁻¹ ^ (2 * M) = K := by
    simpa only [V, K, s, Q, M] using
      centralCore_vwp_scalar_succ a q N ha hq hs htailScalar
  have hscalar : V * S * ps * pb * pc * sx = K * se * sd₁ * sd₂ := by
    calc
      V * S * ps * pb * pc * sx = V * (S * ps * pb * pc * sx) := by ring
      _ = V * (Q⁻¹ ^ (2 * M) * se * sd₁ * sd₂) := by rw [hbalance]
      _ = (V * Q⁻¹ ^ (2 * M)) * se * sd₁ * sd₂ := by ring
      _ = K * se * sd₁ * sd₂ := by rw [hvwp]
  have hcancel := centralCore_reverse_cancel_atoms V S ps pb pc sx se sd₁
    sd₂ K A B C D E PA Pq F G hse hsd₁ hsd₂ hE hPA hPq hF hG
    hscalar
  simpa only [centralCoreUnsplit342, centralCoreClosed342Succ,
    V, S, ps, pb, pc, sx, se, sd₁, sd₂, K, A, B, C, D, E, PA,
    Pq, F, G, s, e, R, Q, M, hrs, hrb, hrc, hre, hrx, hrd] using hcancel

/-- The exact central normalization itself equals the audited positive-radius
closed product at every regular positive radius. -/
theorem exactCentralCore342_eq_closed342Succ
    {a q : ℂ} {N : ℕ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hreg : CentralCoreFiniteAdmissible342 a q (N + 1)) :
    exactCentralCore342 a q (N + 1) =
      centralCoreClosed342Succ a q N :=
  (exactCentralCore342_eq_unsplit ha hq hreg).trans
    (centralCoreUnsplit342_eq_closed342Succ ha hq hreg)

/-- The infinite product approached by the exact central core. -/
noncomputable def centralCoreLimit342 (a q : ℂ) : ℂ :=
  let Q := q ^ 2
  (-(1 - a ^ 2 * Q) / (a ^ 2 * Q)) *
    (qPochhammerInfinity (1 / a) Q *
      qPochhammerInfinity (q / a) Q *
      qPochhammerInfinity (-a * q ^ 3) Q) /
    (qPochhammerInfinity (a ^ 2 * Q ^ 2) Q *
      qPochhammerInfinity q Q *
      qPochhammerInfinity (1 / (a ^ 2 * Q)) Q)

/-- Denominator nonvanishing needed to take the quotient limit of the
audited closed central product.  The last clause controls both moving
coupled products. -/
def CentralCoreLimitAdmissible342 (a q : ℂ) : Prop :=
  qPochhammerInfinity (a ^ 2 * (q ^ 2) ^ 2) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity q (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (1 / (a ^ 2 * (q ^ 2))) (q ^ 2) ≠ 0 ∧
  qPochhammerInfinity (1 / a ^ 2) (q ^ 2) ≠ 0

/-- The Watson two-sided product package contains the four fixed products
needed by the closed central-core limit. -/
theorem centralCoreLimitAdmissible342_of_products
    {a q : ℂ} (hprod : WatsonCauchyProductRegular a q) :
    CentralCoreLimitAdmissible342 a q :=
  ⟨hprod.SQ_forward, hprod.q_forward,
    hprod.SQ_backward, hprod.S_backward⟩

/-- The audited closed central product has the expected infinite-product
limit.  This theorem is independent of the pending finite reversal lemma
identifying it with `exactCentralCore342` at positive radius. -/
theorem tendsto_centralCoreClosed342Succ
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hden : CentralCoreLimitAdmissible342 a q) :
    Tendsto (centralCoreClosed342Succ a q) atTop
      (nhds (centralCoreLimit342 a q)) := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hsucc : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have hQ2 : ‖Q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by norm_num)
  have hpow2 : Tendsto (fun N : ℕ => (Q ^ 2) ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ2
  have hodd : Tendsto (fun N : ℕ => Q ^ (2 * N + 1)) atTop (nhds 0) := by
    have hmul : Tendsto (fun N : ℕ => Q * (Q ^ 2) ^ N)
        atTop (nhds (Q * 0)) := tendsto_const_nhds.mul hpow2
    have heq : (fun N : ℕ => Q ^ (2 * N + 1)) =
        (fun N : ℕ => Q * (Q ^ 2) ^ N) := by
      funext N
      rw [pow_succ', pow_mul]
    rw [heq]
    simpa only [mul_zero] using hmul
  have hscalar : Tendsto
      (fun N : ℕ =>
        -(1 - a ^ 2 * Q) /
          (a ^ 2 * Q * (1 - Q ^ (2 * N + 1) / a ^ 2)))
      atTop (nhds (-(1 - a ^ 2 * Q) / (a ^ 2 * Q))) := by
    have hinner : Tendsto
        (fun N : ℕ => 1 - Q ^ (2 * N + 1) / a ^ 2)
        atTop (nhds 1) := by
      convert tendsto_const_nhds.sub (hodd.div_const (a ^ 2)) using 1 <;> (try rfl) <;>
        norm_num
    have hdenom : Tendsto
        (fun N : ℕ => a ^ 2 * Q *
          (1 - Q ^ (2 * N + 1) / a ^ 2))
        atTop (nhds (a ^ 2 * Q * 1)) :=
      tendsto_const_nhds.mul hinner
    convert tendsto_const_nhds.div hdenom
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hQ0) one_ne_zero)
      using 1 <;> (try rfl) <;> ring
  obtain ⟨ha2Q2, hqprod, hrecip, hmove⟩ := hden
  have hfixed (x : ℂ) : Tendsto
      (fun N : ℕ => Upstream.finiteQPoch x Q (N + 1))
      atTop (nhds (qPochhammerInfinity x Q)) :=
    (tendsto_finiteQPoch_atTop x Q hQ).comp hsucc
  have hcoupled := tendsto_finiteQPoch_coupled_one
    (1 / a ^ 2) Q hQ hmove
  have hmoveNum : Tendsto
      (fun N : ℕ =>
        Upstream.finiteQPoch (Q ^ (N + 1) / a ^ 2) Q (N + 1))
      atTop (nhds 1) := by
    have hc : Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch (1 / a ^ 2 * Q ^ (N + 1)) Q (N + 1))
        atTop (nhds 1) := by
      first | exact hcoupled.comp hsucc | (have hsimpa_aux := hcoupled.comp hsucc; simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hcoupled.comp hsucc; simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.comp_apply; simpa only [Function.comp_apply] using hcoupled.comp hsucc) | simpa only [Function.comp_apply] using hcoupled.comp hsucc
    exact hc.congr (fun N => by
      rw [show Q ^ (N + 1) / a ^ 2 =
        1 / a ^ 2 * Q ^ (N + 1) by ring])
  have hpow : Tendsto (fun N : ℕ => Q ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hlast : Tendsto
      (fun N : ℕ => 1 - (Q ^ N / a ^ 2) * Q ^ N)
      atTop (nhds 1) := by
    have hz : Tendsto (fun N : ℕ => (Q ^ N / a ^ 2) * Q ^ N)
        atTop (nhds 0) := by
      convert (hpow.div_const (a ^ 2)).mul hpow using 1 <;> (try rfl) <;> norm_num
    convert tendsto_const_nhds.sub hz using 1 <;> (try rfl) <;> norm_num
  have hmoveDen : Tendsto
      (fun N : ℕ =>
        Upstream.finiteQPoch (Q ^ N / a ^ 2) Q (N + 1))
      atTop (nhds 1) := by
    have hmul := hcoupled.mul hlast
    convert hmul using 1 <;> (try rfl)
    · funext N
      rw [show Q ^ N / a ^ 2 = 1 / a ^ 2 * Q ^ N by ring]
      rw [Upstream.finiteQPoch_succ]
    · norm_num
  have hnum := (((hmoveNum.mul (hfixed (1 / a))).mul
      (hfixed (q / a))).mul (hfixed (-a * q ^ 3)))
  have hdenom := (((hfixed (a ^ 2 * Q ^ 2)).mul (hfixed q)).mul
      hmoveDen).mul (hfixed (1 / (a ^ 2 * Q)))
  have hquot := hnum.div hdenom
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha2Q2 hqprod) one_ne_zero) hrecip)
  have hclosed (N : ℕ) : centralCoreClosed342Succ a q N =
      (-(1 - a ^ 2 * Q) /
        (a ^ 2 * Q * (1 - Q ^ (2 * N + 1) / a ^ 2))) *
      ((Upstream.finiteQPoch (Q ^ (N + 1) / a ^ 2) Q (N + 1) *
          Upstream.finiteQPoch (1 / a) Q (N + 1) *
          Upstream.finiteQPoch (q / a) Q (N + 1) *
          Upstream.finiteQPoch (-a * q ^ 3) Q (N + 1)) /
        (Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q (N + 1) *
          Upstream.finiteQPoch q Q (N + 1) *
          Upstream.finiteQPoch (Q ^ N / a ^ 2) Q (N + 1) *
          Upstream.finiteQPoch (1 / (a ^ 2 * Q)) Q (N + 1))) := by
    dsimp only [centralCoreClosed342Succ, Q]
    rw [div_eq_mul_inv]
    ring
  have hlimit : centralCoreLimit342 a q =
      (-(1 - a ^ 2 * Q) / (a ^ 2 * Q)) *
      ((1 * qPochhammerInfinity (1 / a) Q *
          qPochhammerInfinity (q / a) Q *
          qPochhammerInfinity (-a * q ^ 3) Q) /
        (qPochhammerInfinity (a ^ 2 * Q ^ 2) Q *
          qPochhammerInfinity q Q * 1 *
          qPochhammerInfinity (1 / (a ^ 2 * Q)) Q)) := by
    dsimp only [centralCoreLimit342, Q]
    rw [div_eq_mul_inv]
    ring
  rw [hlimit]
  exact (hscalar.mul hquot).congr (fun N => (hclosed N).symm)

/-- Removing the first term of a sequence does not change its limit.  This
filter-level form avoids requiring any separation property on the codomain. -/
private theorem tendsto_of_tendsto_succ342
    {X : Type*} [TopologicalSpace X] {f : ℕ → X} {x : X}
    (h : Tendsto (fun n : ℕ => f (n + 1)) atTop (nhds x)) :
    Tendsto f atTop (nhds x) := by
  rw [tendsto_def] at h ⊢
  intro t ht
  have hev : ∀ᶠ n : ℕ in atTop, f (n + 1) ∈ t := h t ht
  obtain ⟨k, hk⟩ := eventually_atTop.1 hev
  apply eventually_atTop.2
  refine ⟨k + 1, ?_⟩
  intro n hn
  have hnpos : 1 ≤ n := by omega
  have hkn : k ≤ n - 1 := by omega
  simpa only [Nat.sub_add_cancel hnpos] using hk (n - 1) hkn

/-- Conditional analytic transfer from the audited finite identity.  The
remaining regularity theorem is deliberately isolated in the eventual
hypothesis, so no exceptional specialization is hidden in the limit proof. -/
theorem tendsto_exactCentralCore342_succ_of_eventually_admissible
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hden : CentralCoreLimitAdmissible342 a q)
    (hreg : ∀ᶠ N : ℕ in atTop,
      CentralCoreFiniteAdmissible342 a q (N + 1)) :
    Tendsto (fun N : ℕ => exactCentralCore342 a q (N + 1)) atTop
      (nhds (centralCoreLimit342 a q)) := by
  apply (tendsto_centralCoreClosed342Succ ha hq hqn hden).congr'
  filter_upwards [hreg] with N hN
  exact (exactCentralCore342_eq_closed342Succ ha hq hN).symm

/-- Unshifted conditional limit of the exact central normalization. -/
theorem tendsto_exactCentralCore342_of_eventually_admissible
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hden : CentralCoreLimitAdmissible342 a q)
    (hreg : ∀ᶠ N : ℕ in atTop,
      CentralCoreFiniteAdmissible342 a q (N + 1)) :
    Tendsto (exactCentralCore342 a q) atTop
      (nhds (centralCoreLimit342 a q)) :=
  tendsto_of_tendsto_succ342
    (tendsto_exactCentralCore342_succ_of_eventually_admissible
      ha hq hqn hden hreg)

/-- The exact central normalization converges under the same two-sided
product package already used by the finite Watson specialization. -/
theorem tendsto_exactCentralCore342
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) :
    Tendsto (exactCentralCore342 a q) atTop
      (nhds (centralCoreLimit342 a q)) := by
  apply tendsto_exactCentralCore342_of_eventually_admissible ha hq hqn
    (centralCoreLimitAdmissible342_of_products hprod)
  exact Eventually.of_forall fun N =>
    centralCoreFiniteAdmissible342_of_products_succ ha hq hqn hprod N

/-- Successor-indexed form of the exact central-core limit. -/
theorem tendsto_exactCentralCore342_succ
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) :
    Tendsto (fun N : ℕ => exactCentralCore342 a q (N + 1)) atTop
      (nhds (centralCoreLimit342 a q)) :=
  (tendsto_exactCentralCore342 ha hq hqn hprod).comp
    (tendsto_add_atTop_nat 1)

end RNotes.PartII.Chapter03.Entry_3_4_2


