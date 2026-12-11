-- Prove2me | Definitions.hex_59.hex_b0.Def_RNotes_P2M_PartI_entry_4_5_1_aux
-- name    : RNotes_P2M_PartI_entry_4_5_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T14:55:00.896467+00:00
-- url     : https://prove2.me/theorems/59b0623e-861f-56cc-bd0f-37c4a6de7e23
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_5_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_5_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 61 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_5_1_aux of the rnote repository at latest.

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_a1.hex_f7.Def_RNotes_P2M_PartI_entry_4_2_2_e
import Definitions.hex_0b.hex_32.Def_RNotes_P2M_PartI_corollary_4_2_1_h
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for Entry 4.5.1 (a)-(d).

The generic Rogers--Fine partial theta identity (A0--A7) and its
specialisations to the four unilateral sums of Entry 4.5.1 (C0--C7).
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open RNotes.PartII.Chapter01

set_option maxHeartbeats 1000000

noncomputable section

/-- The unilateral series `G(x,Q;n) = (-1)^n x^(2n) Q^(n(n-1)/2) / (x;Q)_(n+1)`. -/
noncomputable def e451_G (x Q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n * x^(2*n) * Q^(Entry_1_6_1.backwardTriangular n) /
    RNotes.Upstream.finiteQPoch x Q (n+1)

/-- The first piece of the partial theta series. -/
noncomputable def e451_P1 (x Q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n * x^(3*n) * Q^(Entry_1_6_1.backwardTriangular n + n^2)

/-- The second piece of the partial theta series. -/
noncomputable def e451_P2 (x Q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n * x^(3*n+1) * Q^(Entry_1_6_1.backwardTriangular n + n^2 + n)

/-- The first theta factor in the statements of (c) and (d). -/
noncomputable def e451_T1 (q : ℂ) (n : ℕ) : ℂ :=
  ch04AlternatingTerm 15 7 0 q (n:ℤ) * (1 + q^(8*n+4))

/-- The second theta factor in the statements of (c) and (d). -/
noncomputable def e451_T2 (q : ℂ) (n : ℕ) : ℂ :=
  ch04AlternatingTerm 15 13 2 q (n:ℤ) * (1 + q^(2*n+1))

/-! ## A. The generic Rogers--Fine partial theta -/

/-- `2 * backwardTriangular n = n^2 - n` in `ℤ`. -/
lemma e451_two_mul_backwardTriangular (n : ℕ) :
    (2 * (Entry_1_6_1.backwardTriangular n : ℤ)) = (n:ℤ)^2 - n := by
  have h := RNotesQseries.two_mul_triangular n
  have hb := Entry_1_6_1.backwardTriangular_add n
  have h' : 2 * (Entry_1_6_1.backwardTriangular n + n : ℕ) = n * (n+1) := by
    rw [hb]; exact h
  have h'' : (2 * (Entry_1_6_1.backwardTriangular n + n : ℕ) : ℤ) =
      (n:ℤ) * ((n:ℤ)+1) := by exact_mod_cast h'
  push_cast at h''
  nlinarith

/-- `(x;Q)_(n+1) = (1-x) * (xQ;Q)_n`. -/
lemma e451_finiteQPoch_succ_eq_shift (x Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x Q (n+1) =
      (1 - x) * RNotes.Upstream.finiteQPoch (x*Q) Q n := by
  rw [RNotes.finiteQPoch_parameter_shift x Q n]
  rw [RNotes.Upstream.finiteQPoch_succ]
  ring

/-- `∏_{j<n}(xQ - x²Q^{j+1}) = (xQ)^n (x;Q)_n`. -/
lemma e451_affine_xQ (x Q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (x*Q) (x^2*Q) Q n =
      (x*Q)^n * RNotes.Upstream.finiteQPoch x Q n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih,
        RNotes.Upstream.finiteQPoch_succ, pow_succ]
      ring

/-- The left term of the reciprocal endpoint is `(1-x) G`. -/
lemma e451_leftTerm_xQ (x Q : ℂ) (hx1 : 1 - x ≠ 0)
    (hw : ∀ n, RNotes.Upstream.finiteQPoch (x*Q) Q n ≠ 0) (n : ℕ) :
    RogersFineReciprocalEndpoint.leftTerm (x^2) (x*Q) Q 0 n =
      (1 - x) * e451_G x Q n := by
  rw [RogersFineReciprocalEndpoint.leftTerm, Entry_1_6_1.affinePochhammer_zero]
  unfold e451_G
  rw [e451_finiteQPoch_succ_eq_shift]
  rw [pow_mul]
  field_simp [hx1, hw n]

/-- The right term of the reciprocal endpoint is `(1-x)(P1 + P2)`. -/
lemma e451_rightTerm_xQ (x Q : ℂ)
    (hw : ∀ n, RNotes.Upstream.finiteQPoch (x*Q) Q n ≠ 0) (n : ℕ) :
    RogersFineReciprocalEndpoint.rightTerm (x^2) (x*Q) Q 0 n =
      (1 - x) * (e451_P1 x Q n + e451_P2 x Q n) := by
  rw [RogersFineReciprocalEndpoint.rightTerm, Entry_1_6_1.affinePochhammer_zero,
    e451_affine_xQ]
  simp only [zero_mul]
  rw [show RNotes.Upstream.finiteQPoch 0 Q n = 1 by
    simp [RNotes.Upstream.finiteQPoch]]
  simp only [inv_one, mul_one]
  unfold e451_P1 e451_P2
  have hn : n + n * (n - 1) = n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => simp; ring
  have hx3 : x ^ (2*n) * x^n = x^(3*n) := by
    rw [← pow_add]; congr 1; omega
  have hq2 : Q ^ n * Q ^ (n * (n - 1)) = Q ^ (n ^ 2) := by
    rw [← pow_add, hn]
  have hkey : RNotes.Upstream.finiteQPoch x Q n * (1 - x^2 * Q^(2*n)) =
      (1-x) * (1 + x*Q^n) * RNotes.Upstream.finiteQPoch (x*Q) Q n := by
    have hshift := RNotes.finiteQPoch_parameter_shift x Q n
    have hfac : (1 - x^2 * Q^(2*n)) = (1 - x*Q^n) * (1 + x*Q^n) := by ring
    rw [hfac]
    calc
      RNotes.Upstream.finiteQPoch x Q n * ((1 - x*Q^n) * (1 + x*Q^n))
          = ((1 - x*Q^n) * RNotes.Upstream.finiteQPoch x Q n) * (1 + x*Q^n) := by ring
      _ = ((1-x) * RNotes.Upstream.finiteQPoch (x*Q) Q n) * (1 + x*Q^n) := by rw [← hshift]
      _ = (1-x) * (1 + x*Q^n) * RNotes.Upstream.finiteQPoch (x*Q) Q n := by ring
  rw [show (x^2)^n = x^(2*n) by rw [pow_mul]]
  rw [show (x*Q)^n = x^n * Q^n by rw [mul_pow]]
  calc
    (-1 : ℂ)^n * x^(2*n) * Q^(Entry_1_6_1.backwardTriangular n) *
          (x^n * Q^n * RNotes.Upstream.finiteQPoch x Q n) *
          Q^(n*(n-1)) * (1 - x^2 * Q^(2*n)) *
          (RNotes.Upstream.finiteQPoch (x*Q) Q n)⁻¹
        = (-1 : ℂ)^n * (x^(2*n) * x^n) *
            (Q^(Entry_1_6_1.backwardTriangular n) * Q^n * Q^(n*(n-1))) *
            RNotes.Upstream.finiteQPoch x Q n * (1 - x^2 * Q^(2*n)) *
            (RNotes.Upstream.finiteQPoch (x*Q) Q n)⁻¹ := by ring
    _ = (-1 : ℂ)^n * x^(3*n) * Q^(Entry_1_6_1.backwardTriangular n + n^2) *
          (RNotes.Upstream.finiteQPoch x Q n * (1 - x^2 * Q^(2*n))) *
          (RNotes.Upstream.finiteQPoch (x*Q) Q n)⁻¹ := by
        rw [hx3]
        rw [show Q^(Entry_1_6_1.backwardTriangular n) * Q^n * Q^(n*(n-1)) =
            Q^(Entry_1_6_1.backwardTriangular n + n^2) by
          rw [← pow_add, ← pow_add]
          congr 1
          omega]
        ring
    _ = (-1 : ℂ)^n * x^(3*n) * Q^(Entry_1_6_1.backwardTriangular n + n^2) *
          ((1-x) * (1 + x*Q^n) * RNotes.Upstream.finiteQPoch (x*Q) Q n) *
          (RNotes.Upstream.finiteQPoch (x*Q) Q n)⁻¹ := by rw [hkey]
    _ = (1-x) * ((-1 : ℂ)^n * x^(3*n) * Q^(Entry_1_6_1.backwardTriangular n + n^2) +
          (-1 : ℂ)^n * x^(3*n+1) * Q^(Entry_1_6_1.backwardTriangular n + n^2 + n)) := by
        rw [show x^(3*n+1) = x^(3*n) * x by rw [pow_succ]]
        rw [show Q^(Entry_1_6_1.backwardTriangular n + n^2 + n) =
            Q^(Entry_1_6_1.backwardTriangular n + n^2) * Q^n by rw [pow_add]]
        field_simp [hw n]

/-- The partial theta series is summable (first piece). -/
lemma e451_P1_summable (x Q : ℂ) (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable (e451_P1 x Q) := by
  have hx3 : ‖x‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hgeom : Summable (fun n : ℕ => (‖x‖ ^ 3) ^ n) :=
    summable_geometric_of_lt_one (pow_nonneg (norm_nonneg x) 3) hx3
  apply hgeom.of_norm_bounded
  intro n
  unfold e451_P1
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [show ‖x‖ ^ (3 * n) = (‖x‖ ^ 3) ^ n by rw [pow_mul]]
  have hpow : ‖Q‖ ^ (Entry_1_6_1.backwardTriangular n + n^2) ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    (‖x‖ ^ 3) ^ n * ‖Q ^ (Entry_1_6_1.backwardTriangular n + n^2)‖
        = (‖x‖ ^ 3) ^ n * ‖Q‖ ^ (Entry_1_6_1.backwardTriangular n + n^2) := by rw [norm_pow]
    _ ≤ (‖x‖ ^ 3) ^ n * 1 := by gcongr
    _ = (‖x‖ ^ 3) ^ n := by ring

/-- The partial theta series is summable (second piece). -/
lemma e451_P2_summable (x Q : ℂ) (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable (e451_P2 x Q) := by
  have hx3 : ‖x‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hgeom : Summable (fun n : ℕ => (‖x‖ ^ 3) ^ n) :=
    summable_geometric_of_lt_one (pow_nonneg (norm_nonneg x) 3) hx3
  apply hgeom.of_norm_bounded
  intro n
  unfold e451_P2
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [show ‖x‖ ^ (3 * n + 1) = (‖x‖ ^ 3) ^ n * ‖x‖ by
    rw [pow_succ, ← pow_mul]]
  have hpow : ‖Q‖ ^ (Entry_1_6_1.backwardTriangular n + n^2 + n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    (‖x‖ ^ 3) ^ n * ‖x‖ * ‖Q ^ (Entry_1_6_1.backwardTriangular n + n^2 + n)‖
        = (‖x‖ ^ 3) ^ n * ‖x‖ * ‖Q‖ ^ (Entry_1_6_1.backwardTriangular n + n^2 + n) := by
          rw [norm_pow]
    _ ≤ (‖x‖ ^ 3) ^ n * ‖x‖ * 1 := by gcongr
    _ = (‖x‖ ^ 3) ^ n * ‖x‖ := by ring
    _ ≤ (‖x‖ ^ 3) ^ n * 1 := by gcongr
    _ = (‖x‖ ^ 3) ^ n := by ring

/-- The unilateral series `G` is summable. -/
lemma e451_G_summable (x Q : ℂ) (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable (e451_G x Q) := by
  have hinf : RNotes.qPochhammerInfinity x Q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one x Q hx hQ
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound x Q hQ hinf
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch x Q 0)⁻¹).trans (hC 0)
  have hx2 : ‖x‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hgeom : Summable (fun n : ℕ => C * (‖x‖ ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg x) 2) hx2).mul_left C
  apply hgeom.of_norm_bounded
  intro n
  unfold e451_G
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  rw [show ‖x‖ ^ (2 * n) = (‖x‖ ^ 2) ^ n by rw [pow_mul]]
  have hpow : ‖Q‖ ^ (Entry_1_6_1.backwardTriangular n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    (‖x‖ ^ 2) ^ n * ‖Q ^ (Entry_1_6_1.backwardTriangular n)‖ *
          ‖(RNotes.Upstream.finiteQPoch x Q (n+1))⁻¹‖
        = (‖x‖ ^ 2) ^ n * ‖Q‖ ^ (Entry_1_6_1.backwardTriangular n) *
          ‖(RNotes.Upstream.finiteQPoch x Q (n+1))⁻¹‖ := by rw [norm_pow]
    _ ≤ (‖x‖ ^ 2) ^ n * 1 * C := by
        gcongr
        exact hC (n+1)
    _ = C * (‖x‖ ^ 2) ^ n := by ring

/-- The Rogers--Fine partial theta identity `Σ G = Σ (P1 + P2)`. -/
lemma e451_tsum_G_eq_tsum_P (x Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hx : ‖x‖ < 1) :
    (∑' n : ℕ, e451_G x Q n) = ∑' n : ℕ, (e451_P1 x Q n + e451_P2 x Q n) := by
  have hxQ : ‖x*Q‖ < 1 := by
    rw [norm_mul]
    calc ‖x‖ * ‖Q‖ ≤ 1 * ‖Q‖ := by gcongr
      _ = ‖Q‖ := by ring
      _ < 1 := hQ
  have hx2 : ‖x^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hw : ∀ n, RNotes.Upstream.finiteQPoch (x*Q) Q n ≠ 0 :=
    fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one (x*Q) Q hxQ hQ n
  have hb : RogersFine.DenominatorAdmissible (x*Q) Q := hw
  have hend := RogersFineReciprocalEndpoint.endpointIdentity (x^2) (x*Q) Q hQ hQ0 hx2 hb
  rw [RogersFineReciprocalEndpoint.leftSeries,
    RogersFineReciprocalEndpoint.rightSeries] at hend
  have hx1 : 1 - x ≠ 0 := by
    intro h
    have : x = 1 := by linear_combination -h
    rw [this] at hx
    norm_num at hx
  have hleft : (∑' n : ℕ, RogersFineReciprocalEndpoint.leftTerm (x^2) (x*Q) Q 0 n) =
      (1-x) * (∑' n : ℕ, e451_G x Q n) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun n => e451_leftTerm_xQ x Q hx1 hw n)
  have hright : (∑' n : ℕ, RogersFineReciprocalEndpoint.rightTerm (x^2) (x*Q) Q 0 n) =
      (1-x) * (∑' n : ℕ, (e451_P1 x Q n + e451_P2 x Q n)) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun n => e451_rightTerm_xQ x Q hw n)
  rw [hleft, hright] at hend
  exact mul_left_cancel₀ hx1 hend

/-! ## C. Specialisations to q -/

/-- `qPoch` is the recursive finite q-Pochhammer symbol. -/
lemma e451_qPoch_eq_finiteQPoch (a Q : ℂ) (m : ℕ) :
    qPoch a Q m = RNotes.Upstream.finiteQPoch a Q m := by
  simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range a Q m).symm

/-- Normal form of `ch04AlternatingTerm` at a natural index. -/
lemma e451_alt_nat (A B D : ℤ) (E : ℕ) (q : ℂ) (n : ℕ)
    (h : A*(n:ℤ)^2 + B*(n:ℤ) + D = 2*(E:ℤ)) :
    ch04AlternatingTerm A B D q (n:ℤ) = (-1:ℂ)^n * q^E := by
  rw [ch04AlternatingTerm]
  have htoNat : ((A*(n:ℤ)^2 + B*(n:ℤ) + D)/2).toNat = E := by
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
    exact Int.toNat_natCast E
  rw [htoNat, zpow_natCast]

/-- Normal form of `ch04AlternatingTerm` at a negative index. -/
lemma e451_alt_negSucc (A B D : ℤ) (E : ℕ) (q : ℂ) (n : ℕ)
    (h : A*((n:ℤ)+1)^2 - B*((n:ℤ)+1) + D = 2*(E:ℤ)) :
    ch04AlternatingTerm A B D q (-((n:ℤ)+1)) = -((-1:ℂ)^n * q^E) := by
  rw [ch04AlternatingTerm]
  have htoNat : ((A*(-((n:ℤ)+1))^2 + B*(-((n:ℤ)+1)) + D)/2).toNat = E := by
    rw [show A*(-((n:ℤ)+1))^2 + B*(-((n:ℤ)+1)) + D =
        A*((n:ℤ)+1)^2 - B*((n:ℤ)+1) + D by ring]
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
    exact Int.toNat_natCast E
  rw [htoNat]
  have hsign : (-1:ℂ)^(-((n:ℤ)+1)) = -((-1:ℂ)^n) := by
    rw [show -((n:ℤ)+1) = -((n+1:ℕ):ℤ) by push_cast; ring]
    rw [zpow_neg, zpow_natCast]
    rw [pow_succ, mul_inv, inv_neg_one]
    have h2 : ((-1:ℂ)^n)⁻¹ = (-1:ℂ)^n := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_two, ← pow_mul]
      norm_num
    rw [h2]
    ring
  rw [hsign]
  ring




/-! ## C2. Termwise G identities -/

/-- Power normal form for the `G` numerator. -/
lemma e451_pow_G_gen (q : ℂ) (r k : ℕ) (n : ℕ) :
    q^(k + 2*r*n + 5*Entry_1_6_1.backwardTriangular n) =
      q^k * ((q^r)^(2*n) * (q^5)^(Entry_1_6_1.backwardTriangular n)) := by
  rw [show (q^r)^(2*n) = q^(r*(2*n)) by exact (pow_mul q r (2*n)).symm]
  rw [show (q^5)^(Entry_1_6_1.backwardTriangular n) =
      q^(5*Entry_1_6_1.backwardTriangular n) by exact (pow_mul q 5 (Entry_1_6_1.backwardTriangular n)).symm]
  rw [← pow_add, ← pow_add]
  congr 1
  ring

/-- `ch04FiniteDenTerm 2 3 0 q n = G (q^2) (q^5) n`. -/
lemma e451_C2a (q : ℂ) (n : ℕ) :
    ch04FiniteDenTerm 2 3 0 q n = e451_G (q^2) (q^5) n := by
  rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch]
  unfold e451_G
  have h : (5:ℤ)*(n:ℤ)^2 + 3*(n:ℤ) + 0 =
      2*((0 + 2*2*n + 5*Entry_1_6_1.backwardTriangular n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 5 3 0 (0 + 2*2*n + 5*Entry_1_6_1.backwardTriangular n) q n h]
  rw [e451_pow_G_gen q 2 0 n, pow_zero, one_mul]
  ring

/-- `ch04FiniteDenTerm 3 7 2 q n = q * G (q^3) (q^5) n`. -/
lemma e451_C2b (q : ℂ) (n : ℕ) :
    ch04FiniteDenTerm 3 7 2 q n = q * e451_G (q^3) (q^5) n := by
  rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch]
  unfold e451_G
  have h : (5:ℤ)*(n:ℤ)^2 + 7*(n:ℤ) + 2 =
      2*((1 + 2*3*n + 5*Entry_1_6_1.backwardTriangular n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 5 7 2 (1 + 2*3*n + 5*Entry_1_6_1.backwardTriangular n) q n h]
  rw [e451_pow_G_gen q 3 1 n]
  ring

/-- `ch04FiniteDenTerm 1 (-1) 0 q n = G q (q^5) n`. -/
lemma e451_C2c (q : ℂ) (n : ℕ) :
    ch04FiniteDenTerm 1 (-1) 0 q n = e451_G q (q^5) n := by
  rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch, pow_one]
  unfold e451_G
  have h : (5:ℤ)*(n:ℤ)^2 + (-1)*(n:ℤ) + 0 =
      2*((0 + 2*1*n + 5*Entry_1_6_1.backwardTriangular n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 5 (-1) 0 (0 + 2*1*n + 5*Entry_1_6_1.backwardTriangular n) q n h]
  rw [e451_pow_G_gen q 1 0 n, pow_zero, one_mul, pow_one]
  ring

/-- `ch04FiniteDenTerm 4 11 6 q n = q^3 * G (q^4) (q^5) n`. -/
lemma e451_C2d (q : ℂ) (n : ℕ) :
    ch04FiniteDenTerm 4 11 6 q n = q^3 * e451_G (q^4) (q^5) n := by
  rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch]
  unfold e451_G
  have h : (5:ℤ)*(n:ℤ)^2 + 11*(n:ℤ) + 6 =
      2*((3 + 2*4*n + 5*Entry_1_6_1.backwardTriangular n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 5 11 6 (3 + 2*4*n + 5*Entry_1_6_1.backwardTriangular n) q n h]
  rw [e451_pow_G_gen q 4 3 n]
  ring


/-! ## C3. Termwise P identities -/

/-- Power normal form for the `P1` numerator with a shift. -/
lemma e451_pow_P1_shift (q : ℂ) (r k : ℕ) (n : ℕ) :
    q^k * ((q^r)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2)) =
      q^(k + 3*r*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2) := by
  rw [show (q^r)^(3*n) = q^(r*(3*n)) by exact (pow_mul q r (3*n)).symm]
  rw [show (q^5)^(Entry_1_6_1.backwardTriangular n + n^2) =
      q^(5*(Entry_1_6_1.backwardTriangular n + n^2)) by
        exact (pow_mul q 5 (Entry_1_6_1.backwardTriangular n + n^2)).symm]
  rw [← pow_add, ← pow_add]
  congr 1
  ring

/-- Power normal form for the `P2` numerator with a shift. -/
lemma e451_pow_P2_shift (q : ℂ) (r k : ℕ) (n : ℕ) :
    q^k * ((q^r)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n)) =
      q^(k + 3*r*n + r + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n) := by
  rw [show (q^r)^(3*n+1) = q^(r*(3*n+1)) by exact (pow_mul q r (3*n+1)).symm]
  rw [show (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n) =
      q^(5*(Entry_1_6_1.backwardTriangular n + n^2 + n)) by
        exact (pow_mul q 5 (Entry_1_6_1.backwardTriangular n + n^2 + n)).symm]
  rw [← pow_add, ← pow_add]
  congr 1
  ring

/-- `P1 (q^2) (q^5) n = alt(7,0)`. -/
lemma e451_C3a (q : ℂ) (n : ℕ) :
    e451_P1 (q^2) (q^5) n = ch04AlternatingTerm 15 7 0 q (n:ℤ) := by
  unfold e451_P1
  have h : (15:ℤ)*(n:ℤ)^2 + 7*(n:ℤ) + 0 =
      2*((0 + 3*2*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 7 0 (0 + 3*2*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2) q n h]
  rw [show (-1:ℂ)^n * (q^2)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2) =
      (-1:ℂ)^n * (q^0 * ((q^2)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2))) by ring]
  rw [e451_pow_P1_shift q 2 0 n]

/-- `P2 (q^2) (q^5) n = alt(17,4)`. -/
lemma e451_C3b (q : ℂ) (n : ℕ) :
    e451_P2 (q^2) (q^5) n = ch04AlternatingTerm 15 17 4 q (n:ℤ) := by
  unfold e451_P2
  have h : (15:ℤ)*(n:ℤ)^2 + 17*(n:ℤ) + 4 =
      2*((0 + 3*2*n + 2 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 17 4 (0 + 3*2*n + 2 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n) q n h]
  rw [show (-1:ℂ)^n * (q^2)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n) =
      (-1:ℂ)^n * (q^0 * ((q^2)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n))) by ring]
  rw [e451_pow_P2_shift q 2 0 n]

/-- `q * P1 (q^3) (q^5) n = alt(13,2)`. -/
lemma e451_C3c (q : ℂ) (n : ℕ) :
    q * e451_P1 (q^3) (q^5) n = ch04AlternatingTerm 15 13 2 q (n:ℤ) := by
  unfold e451_P1
  have h : (15:ℤ)*(n:ℤ)^2 + 13*(n:ℤ) + 2 =
      2*((1 + 3*3*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 13 2 (1 + 3*3*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2) q n h]
  rw [show q * ((-1:ℂ)^n * (q^3)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2)) =
      (-1:ℂ)^n * (q^1 * ((q^3)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2))) by ring]
  rw [e451_pow_P1_shift q 3 1 n]

/-- `q * P2 (q^3) (q^5) n = alt(23,8)`. -/
lemma e451_C3d (q : ℂ) (n : ℕ) :
    q * e451_P2 (q^3) (q^5) n = ch04AlternatingTerm 15 23 8 q (n:ℤ) := by
  unfold e451_P2
  have h : (15:ℤ)*(n:ℤ)^2 + 23*(n:ℤ) + 8 =
      2*((1 + 3*3*n + 3 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 23 8 (1 + 3*3*n + 3 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n) q n h]
  rw [show q * ((-1:ℂ)^n * (q^3)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n)) =
      (-1:ℂ)^n * (q^1 * ((q^3)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n))) by ring]
  rw [e451_pow_P2_shift q 3 1 n]

/-- Power normal form for `P1` at `r = 1`. -/
lemma e451_pow_P1_one (q : ℂ) (n : ℕ) :
    q^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2) =
      q^(3*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2) := by
  rw [show (q^5)^(Entry_1_6_1.backwardTriangular n + n^2) =
      q^(5*(Entry_1_6_1.backwardTriangular n + n^2)) by
        exact (pow_mul q 5 (Entry_1_6_1.backwardTriangular n + n^2)).symm]
  rw [← pow_add]
  congr 1
  ring

/-- Power normal form for `P2` at `r = 1`. -/
lemma e451_pow_P2_one (q : ℂ) (n : ℕ) :
    q^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n) =
      q^(3*n+1 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n) := by
  rw [show (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n) =
      q^(5*(Entry_1_6_1.backwardTriangular n + n^2 + n)) by
        exact (pow_mul q 5 (Entry_1_6_1.backwardTriangular n + n^2 + n)).symm]
  rw [← pow_add]
  congr 1
  ring

/-- `P1 q (q^5) n = alt(1,0)`. -/
lemma e451_C3e (q : ℂ) (n : ℕ) :
    e451_P1 q (q^5) n = ch04AlternatingTerm 15 1 0 q (n:ℤ) := by
  unfold e451_P1
  have h : (15:ℤ)*(n:ℤ)^2 + 1*(n:ℤ) + 0 =
      2*((0 + 3*1*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 1 0 (0 + 3*1*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2) q n h]
  rw [show (-1:ℂ)^n * q^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2) =
      (-1:ℂ)^n * (q^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2)) by ring]
  rw [e451_pow_P1_one q n]
  congr 1
  ring

/-- `P2 q (q^5) n = alt(11,2)`. -/
lemma e451_C3f (q : ℂ) (n : ℕ) :
    e451_P2 q (q^5) n = ch04AlternatingTerm 15 11 2 q (n:ℤ) := by
  unfold e451_P2
  have h : (15:ℤ)*(n:ℤ)^2 + 11*(n:ℤ) + 2 =
      2*((0 + 3*1*n + 1 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 11 2 (0 + 3*1*n + 1 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n) q n h]
  rw [show (-1:ℂ)^n * q^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n) =
      (-1:ℂ)^n * (q^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n)) by ring]
  rw [e451_pow_P2_one q n]
  congr 1
  ring

/-- `q^3 * P1 (q^4) (q^5) n = alt(19,6)`. -/
lemma e451_C3g (q : ℂ) (n : ℕ) :
    q^3 * e451_P1 (q^4) (q^5) n = ch04AlternatingTerm 15 19 6 q (n:ℤ) := by
  unfold e451_P1
  have h : (15:ℤ)*(n:ℤ)^2 + 19*(n:ℤ) + 6 =
      2*((3 + 3*4*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 19 6 (3 + 3*4*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2) q n h]
  rw [show q^3 * ((-1:ℂ)^n * (q^4)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2)) =
      (-1:ℂ)^n * (q^3 * ((q^4)^(3*n) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2))) by ring]
  rw [e451_pow_P1_shift q 4 3 n]

/-- `q^3 * P2 (q^4) (q^5) n = alt(29,14)`. -/
lemma e451_C3h (q : ℂ) (n : ℕ) :
    q^3 * e451_P2 (q^4) (q^5) n = ch04AlternatingTerm 15 29 14 q (n:ℤ) := by
  unfold e451_P2
  have h : (15:ℤ)*(n:ℤ)^2 + 29*(n:ℤ) + 14 =
      2*((3 + 3*4*n + 4 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n : ℕ) : ℤ) := by
    have hbt := e451_two_mul_backwardTriangular n
    push_cast
    nlinarith [hbt]
  rw [e451_alt_nat 15 29 14 (3 + 3*4*n + 4 + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 5*n) q n h]
  rw [show q^3 * ((-1:ℂ)^n * (q^4)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n)) =
      (-1:ℂ)^n * (q^3 * ((q^4)^(3*n+1) * (q^5)^(Entry_1_6_1.backwardTriangular n + n^2 + n))) by ring]
  rw [e451_pow_P2_shift q 4 3 n]

/-! ## C4. The four unilateral sums as sums of alternating terms -/

/-- `S1 = Σ (a + c)`. -/
lemma e451_C4a (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n) =
      ∑' n : ℕ, (ch04AlternatingTerm 15 7 0 q (n:ℤ) + ch04AlternatingTerm 15 17 4 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5ne : q^5 ≠ 0 := pow_ne_zero 5 hq0
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  calc
    (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n)
        = ∑' n : ℕ, e451_G (q^2) (q^5) n := tsum_congr (fun n => e451_C2a q n)
    _ = ∑' n : ℕ, (e451_P1 (q^2) (q^5) n + e451_P2 (q^2) (q^5) n) :=
        e451_tsum_G_eq_tsum_P (q^2) (q^5) hq5 hq5ne hq2
    _ = ∑' n : ℕ, (ch04AlternatingTerm 15 7 0 q (n:ℤ) + ch04AlternatingTerm 15 17 4 q (n:ℤ)) :=
        tsum_congr (fun n => by rw [e451_C3a q n, e451_C3b q n])

/-- `S2 = Σ (b + d)`. -/
lemma e451_C4b (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n) =
      ∑' n : ℕ, (ch04AlternatingTerm 15 13 2 q (n:ℤ) + ch04AlternatingTerm 15 23 8 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5ne : q^5 ≠ 0 := pow_ne_zero 5 hq0
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  calc
    (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n)
        = ∑' n : ℕ, q * e451_G (q^3) (q^5) n := tsum_congr (fun n => e451_C2b q n)
    _ = q * ∑' n : ℕ, e451_G (q^3) (q^5) n := by rw [tsum_mul_left]
    _ = q * ∑' n : ℕ, (e451_P1 (q^3) (q^5) n + e451_P2 (q^3) (q^5) n) := by
        rw [e451_tsum_G_eq_tsum_P (q^3) (q^5) hq5 hq5ne hq3]
    _ = ∑' n : ℕ, q * (e451_P1 (q^3) (q^5) n + e451_P2 (q^3) (q^5) n) := by
        rw [← tsum_mul_left]
    _ = ∑' n : ℕ, (q * e451_P1 (q^3) (q^5) n + q * e451_P2 (q^3) (q^5) n) :=
        tsum_congr (fun n => by ring)
    _ = ∑' n : ℕ, (ch04AlternatingTerm 15 13 2 q (n:ℤ) + ch04AlternatingTerm 15 23 8 q (n:ℤ)) :=
        tsum_congr (fun n => by rw [e451_C3c q n, e451_C3d q n])

/-- `B1 = Σ (a' + c')`. -/
lemma e451_C4c (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, ch04FiniteDenTerm 1 (-1) 0 q n) =
      ∑' n : ℕ, (ch04AlternatingTerm 15 1 0 q (n:ℤ) + ch04AlternatingTerm 15 11 2 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5ne : q^5 ≠ 0 := pow_ne_zero 5 hq0
  calc
    (∑' n : ℕ, ch04FiniteDenTerm 1 (-1) 0 q n)
        = ∑' n : ℕ, e451_G q (q^5) n := tsum_congr (fun n => e451_C2c q n)
    _ = ∑' n : ℕ, (e451_P1 q (q^5) n + e451_P2 q (q^5) n) :=
        e451_tsum_G_eq_tsum_P q (q^5) hq5 hq5ne hq
    _ = ∑' n : ℕ, (ch04AlternatingTerm 15 1 0 q (n:ℤ) + ch04AlternatingTerm 15 11 2 q (n:ℤ)) :=
        tsum_congr (fun n => by rw [e451_C3e q n, e451_C3f q n])

/-- `B2 = Σ (b' + d')`. -/
lemma e451_C4d (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, ch04FiniteDenTerm 4 11 6 q n) =
      ∑' n : ℕ, (ch04AlternatingTerm 15 19 6 q (n:ℤ) + ch04AlternatingTerm 15 29 14 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5ne : q^5 ≠ 0 := pow_ne_zero 5 hq0
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  calc
    (∑' n : ℕ, ch04FiniteDenTerm 4 11 6 q n)
        = ∑' n : ℕ, q^3 * e451_G (q^4) (q^5) n := tsum_congr (fun n => e451_C2d q n)
    _ = q^3 * ∑' n : ℕ, e451_G (q^4) (q^5) n := by rw [tsum_mul_left]
    _ = q^3 * ∑' n : ℕ, (e451_P1 (q^4) (q^5) n + e451_P2 (q^4) (q^5) n) := by
        rw [e451_tsum_G_eq_tsum_P (q^4) (q^5) hq5 hq5ne hq4]
    _ = ∑' n : ℕ, q^3 * (e451_P1 (q^4) (q^5) n + e451_P2 (q^4) (q^5) n) := by
        rw [← tsum_mul_left]
    _ = ∑' n : ℕ, (q^3 * e451_P1 (q^4) (q^5) n + q^3 * e451_P2 (q^4) (q^5) n) :=
        tsum_congr (fun n => by ring)
    _ = ∑' n : ℕ, (ch04AlternatingTerm 15 19 6 q (n:ℤ) + ch04AlternatingTerm 15 29 14 q (n:ℤ)) :=
        tsum_congr (fun n => by rw [e451_C3g q n, e451_C3h q n])

/-! ## C5. Summability of the alternating terms -/

/-- `a_n = alt(7,0)` is summable. -/
lemma e451_C5a (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 7 0 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (e451_P1_summable (q^2) (q^5) hq2 hq5).congr (fun n => e451_C3a q n)

/-- `b_n = alt(13,2)` is summable. -/
lemma e451_C5b (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 13 2 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact ((e451_P1_summable (q^3) (q^5) hq3 hq5).mul_left q).congr
    (fun n => e451_C3c q n)

/-- `c_n = alt(17,4)` is summable. -/
lemma e451_C5c (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 17 4 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (e451_P2_summable (q^2) (q^5) hq2 hq5).congr (fun n => e451_C3b q n)

/-- `d_n = alt(23,8)` is summable. -/
lemma e451_C5d (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 23 8 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact ((e451_P2_summable (q^3) (q^5) hq3 hq5).mul_left q).congr
    (fun n => e451_C3d q n)

/-- `a'_n = alt(1,0)` is summable. -/
lemma e451_C5a' (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 1 0 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (e451_P1_summable q (q^5) hq hq5).congr (fun n => e451_C3e q n)

/-- `b'_n = alt(19,6)` is summable. -/
lemma e451_C5b' (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 19 6 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact ((e451_P1_summable (q^4) (q^5) hq4 hq5).mul_left (q^3)).congr
    (fun n => e451_C3g q n)

/-- `c'_n = alt(11,2)` is summable. -/
lemma e451_C5c' (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 11 2 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (e451_P2_summable q (q^5) hq hq5).congr (fun n => e451_C3f q n)

/-- `d'_n = alt(29,14)` is summable. -/
lemma e451_C5d' (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ch04AlternatingTerm 15 29 14 q (n:ℤ)) := by
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact ((e451_P2_summable (q^4) (q^5) hq4 hq5).mul_left (q^3)).congr
    (fun n => e451_C3h q n)

/-! ## C6. Summability of the theta factors -/

/-- The first theta factor is summable. -/
lemma e451_C6a (q : ℂ) (hq : ‖q‖ < 1) : Summable (e451_T1 q) := by
  change Summable (fun n : ℕ => ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4)))
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hgeom : Summable (fun n : ℕ => (2:ℝ) * ‖q ^ 5‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq5).mul_left 2
  refine Summable.of_norm_bounded hgeom ?_
  intro n
  rw [ch04AlternatingTerm, norm_mul, norm_mul, norm_pow, norm_pow, norm_zpow]
  simp only [norm_neg, norm_one, one_zpow, one_mul]
  have h1 : ‖q‖ ^ ((15 * (n:ℤ)^2 + 7 * (n:ℤ) + 0) / 2).toNat ≤ ‖q‖ ^ (5 * n) := by
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    have hnonneg : (0:ℤ) ≤ (15 * (n:ℤ)^2 + 7 * (n:ℤ) + 0) / 2 := by
      apply Int.ediv_nonneg
      · positivity
      · norm_num
    have h : (5 * n : ℤ) ≤ (15 * (n:ℤ)^2 + 7 * (n:ℤ) + 0) / 2 := by
      have hn : (n:ℤ) ≤ (n:ℤ)^2 := by
        nlinarith [sq_nonneg ((n:ℤ) - 1)]
      omega
    exact_mod_cast h
  have h2 : ‖1 + q ^ (8 * n + 4)‖ ≤ 2 := by
    calc
      ‖1 + q ^ (8 * n + 4)‖ ≤ ‖(1:ℂ)‖ + ‖q ^ (8 * n + 4)‖ := norm_add_le _ _
      _ = 1 + ‖q‖ ^ (8 * n + 4) := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 2 := by norm_num
  have hlast : ‖q‖ ^ (5 * n) * 2 = 2 * (‖q‖ ^ 5) ^ n := by
    rw [← pow_mul]
    ring
  calc
    ‖q‖ ^ ((15 * (n:ℤ)^2 + 7 * (n:ℤ) + 0) / 2).toNat * ‖1 + q ^ (8 * n + 4)‖
        ≤ ‖q‖ ^ (5 * n) * 2 := by gcongr
    _ = 2 * (‖q‖ ^ 5) ^ n := hlast

/-- The second theta factor is summable. -/
lemma e451_C6b (q : ℂ) (hq : ‖q‖ < 1) : Summable (e451_T2 q) := by
  change Summable (fun n : ℕ => ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1)))
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hgeom : Summable (fun n : ℕ => (2:ℝ) * ‖q ^ 5‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq5).mul_left 2
  refine Summable.of_norm_bounded hgeom ?_
  intro n
  rw [ch04AlternatingTerm, norm_mul, norm_mul, norm_pow, norm_pow, norm_zpow]
  simp only [norm_neg, norm_one, one_zpow, one_mul]
  have h1 : ‖q‖ ^ ((15 * (n:ℤ)^2 + 13 * (n:ℤ) + 2) / 2).toNat ≤ ‖q‖ ^ (5 * n) := by
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    have hnonneg : (0:ℤ) ≤ (15 * (n:ℤ)^2 + 13 * (n:ℤ) + 2) / 2 := by
      apply Int.ediv_nonneg
      · positivity
      · norm_num
    have h : (5 * n : ℤ) ≤ (15 * (n:ℤ)^2 + 13 * (n:ℤ) + 2) / 2 := by
      have hn : (n:ℤ) ≤ (n:ℤ)^2 := by
        nlinarith [sq_nonneg ((n:ℤ) - 1)]
      omega
    exact_mod_cast h
  have h2 : ‖1 + q ^ (2 * n + 1)‖ ≤ 2 := by
    calc
      ‖1 + q ^ (2 * n + 1)‖ ≤ ‖(1:ℂ)‖ + ‖q ^ (2 * n + 1)‖ := norm_add_le _ _
      _ = 1 + ‖q‖ ^ (2 * n + 1) := by rw [norm_one, norm_pow]
      _ ≤ 1 + 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 2 := by norm_num
  have hlast : ‖q‖ ^ (5 * n) * 2 = 2 * (‖q‖ ^ 5) ^ n := by
    rw [← pow_mul]
    ring
  calc
    ‖q‖ ^ ((15 * (n:ℤ)^2 + 13 * (n:ℤ) + 2) / 2).toNat * ‖1 + q ^ (2 * n + 1)‖
        ≤ ‖q‖ ^ (5 * n) * 2 := by gcongr
    _ = 2 * (‖q‖ ^ 5) ^ n := hlast

/-! ## C7. The sum identity `S1 + S2 = T1 + T2` -/

/-- Termwise: `alt(7,0) · q^(8n+4) = alt(23,8)`. -/
lemma e451_C7_t1 (q : ℂ) (n : ℕ) :
    ch04AlternatingTerm 15 7 0 q (n:ℤ) * q^(8*n+4) = ch04AlternatingTerm 15 23 8 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*(n:ℤ)^2 + 7*(n:ℤ) + 0 =
      2*((6*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 23*(n:ℤ) + 8 =
      2*((6*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + (8*n+4) : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_nat 15 7 0 _ q n h1, e451_alt_nat 15 23 8 _ q n h2]
  ring

/-- Termwise: `alt(13,2) · q^(2n+1) = alt(17,4)`. -/
lemma e451_C7_t2 (q : ℂ) (n : ℕ) :
    ch04AlternatingTerm 15 13 2 q (n:ℤ) * q^(2*n+1) = ch04AlternatingTerm 15 17 4 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*(n:ℤ)^2 + 13*(n:ℤ) + 2 =
      2*((1 + 9*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 17*(n:ℤ) + 4 =
      2*((1 + 9*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + (2*n+1) : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_nat 15 13 2 _ q n h1, e451_alt_nat 15 17 4 _ q n h2]
  ring

/-- At `q = 0`, every alternating term with `n ≥ 1` vanishes. -/
lemma e451_alt_at_zero (A B D : ℤ) (hA : 2 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (n : ℕ) (hn : n ≠ 0) : ch04AlternatingTerm A B D (0:ℂ) (n:ℤ) = 0 := by
  rw [ch04AlternatingTerm]
  have h1 : (1:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hsq : (1:ℤ) ≤ (n:ℤ)^2 := one_le_pow₀ h1
  have h2 : (2:ℤ) ≤ A * (n:ℤ)^2 + B * (n:ℤ) + D := by
    nlinarith [mul_le_mul hA hsq zero_le_one (by linarith : (0:ℤ) ≤ A),
      mul_nonneg hB (by linarith : (0:ℤ) ≤ (n:ℤ))]
  have h3 : ((A * (n:ℤ)^2 + B * (n:ℤ) + D) / 2).toNat ≠ 0 := by
    generalize A * (n:ℤ)^2 + B * (n:ℤ) + D = S at h2 ⊢
    omega
  rw [zero_pow h3, mul_zero]

/-! ## C8. Bilateral half identities for (a) -/

/-- Normal form of `ch04AlternatingTerm` at a negative natural index. -/
lemma e451_alt_neg_nat (A B D : ℤ) (E : ℕ) (q : ℂ) (n : ℕ)
    (h : A*((-(n:ℤ)))^2 + B*(-(n:ℤ)) + D = 2*(E:ℤ)) :
    ch04AlternatingTerm A B D q (-(n:ℤ)) = (-1:ℂ)^n * q^E := by
  rw [ch04AlternatingTerm]
  have htoNat : ((A*(-(n:ℤ))^2 + B*(-(n:ℤ)) + D)/2).toNat = E := by
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num : (2:ℤ) ≠ 0)]
    exact Int.toNat_natCast E
  rw [htoNat]
  have hsign : (-1:ℂ)^(-(n:ℤ)) = (-1:ℂ)^n := by
    rw [zpow_neg, zpow_natCast]
    have h2 : ((-1:ℂ)^n)⁻¹ = (-1:ℂ)^n := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_two, ← pow_mul]
      norm_num
    rw [h2]
  rw [hsign]

/-- `α(-n) = a_n`. -/
lemma e451_a_neg (q : ℂ) (n : ℕ) :
    ch04AlternatingTerm 15 (-7) 0 q (-(n:ℤ)) = ch04AlternatingTerm 15 7 0 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*(-(n:ℤ))^2 + (-7)*(-(n:ℤ)) + 0 =
      2*((6*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 7*(n:ℤ) + 0 =
      2*((6*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_neg_nat 15 (-7) 0 _ q n h1, e451_alt_nat 15 7 0 _ q n h2]

/-- `α(n+1) = -d_n`. -/
lemma e451_d_succ (q : ℂ) (n : ℕ) :
    ch04AlternatingTerm 15 (-7) 0 q ((n:ℤ)+1) = -ch04AlternatingTerm 15 23 8 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*(((n+1:ℕ)):ℤ)^2 + (-7)*(((n+1:ℕ)):ℤ) + 0 =
      2*((6*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + (8*n+4) : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 23*(n:ℤ) + 8 =
      2*((6*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + (8*n+4) : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have hidx : ((n:ℤ)+1) = (((n+1:ℕ)):ℤ) := by push_cast; ring
  rw [hidx, e451_alt_nat 15 (-7) 0 _ q (n+1) h1, e451_alt_nat 15 23 8 _ q n h2]
  rw [pow_succ]
  ring

/-- `α(-(-(n+1))) = -d_n`. -/
lemma e451_d_negneg (q : ℂ) (n : ℕ) :
    ch04AlternatingTerm 15 (-7) 0 q (-(-(n+1:ℕ):ℤ)) = -ch04AlternatingTerm 15 23 8 q (n:ℤ) := by
  have h : -((-(n+1:ℕ):ℤ)) = (n:ℤ)+1 := by push_cast; ring
  rw [h]; exact e451_d_succ q n

/-- `q · β(n) = b_n`. -/
lemma e451_b_nat (q : ℂ) (n : ℕ) :
    q * ch04AlternatingTerm 15 13 0 q (n:ℤ) = ch04AlternatingTerm 15 13 2 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*(n:ℤ)^2 + 13*(n:ℤ) + 0 =
      2*((9*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 13*(n:ℤ) + 2 =
      2*((1 + 9*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_nat 15 13 0 _ q n h1, e451_alt_nat 15 13 2 _ q n h2]
  ring

/-- `q · β(-(n+1)) = -c_n`. -/
lemma e451_c_negSucc (q : ℂ) (n : ℕ) :
    q * ch04AlternatingTerm 15 13 0 q (-((n:ℤ)+1)) = -ch04AlternatingTerm 15 17 4 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*((n:ℤ)+1)^2 - 13*((n:ℤ)+1) + 0 =
      2*((9*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 2*n + 1 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 17*(n:ℤ) + 4 =
      2*((1 + 9*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 + 2*n + 1 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_negSucc 15 13 0 _ q n h1, e451_alt_nat 15 17 4 _ q n h2]
  ring

/-! ## C8b. Bilateral half identities for (b) -/

/-- `E1(-(n+1)) = -d'_n`, where `E1 = alt(1,0)`, `d' = alt(29,14)`. -/
lemma e451_E1_negSucc (q : ℂ) (n : ℕ) :
    ch04AlternatingTerm 15 1 0 q (-((n:ℤ)+1)) = -ch04AlternatingTerm 15 29 14 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*((n:ℤ)+1)^2 - 1*((n:ℤ)+1) + 0 =
      2*((7 + 17*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 29*(n:ℤ) + 14 =
      2*((7 + 17*n + 5*Entry_1_6_1.backwardTriangular n + 5*n^2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_negSucc 15 1 0 _ q n h1, e451_alt_nat 15 29 14 _ q n h2]

/-- `q · E2(n) = c'_n`, where `E2 = alt(11,0)`, `c' = alt(11,2)`. -/
lemma e451_E2_nat (q : ℂ) (n : ℕ) :
    q * ch04AlternatingTerm 15 11 0 q (n:ℤ) = ch04AlternatingTerm 15 11 2 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*(n:ℤ)^2 + 11*(n:ℤ) + 0 =
      2*((15*Entry_1_6_1.backwardTriangular n + 13*n : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 11*(n:ℤ) + 2 =
      2*((15*Entry_1_6_1.backwardTriangular n + 13*n + 1 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_nat 15 11 0 (15*Entry_1_6_1.backwardTriangular n + 13*n) q n h1,
    e451_alt_nat 15 11 2 (15*Entry_1_6_1.backwardTriangular n + 13*n + 1) q n h2]
  rw [show 15*Entry_1_6_1.backwardTriangular n + 13*n + 1 =
      (15*Entry_1_6_1.backwardTriangular n + 13*n) + 1 by ring, pow_succ]
  ring

/-- `q · E2(-(n+1)) = -b'_n`, where `E2 = alt(11,0)`, `b' = alt(19,6)`. -/
lemma e451_E2_negSucc (q : ℂ) (n : ℕ) :
    q * ch04AlternatingTerm 15 11 0 q (-((n:ℤ)+1)) = -ch04AlternatingTerm 15 19 6 q (n:ℤ) := by
  have hbt := e451_two_mul_backwardTriangular n
  have h1 : (15:ℤ)*((n:ℤ)+1)^2 - 11*((n:ℤ)+1) + 0 =
      2*((15*Entry_1_6_1.backwardTriangular n + 17*n + 2 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  have h2 : (15:ℤ)*(n:ℤ)^2 + 19*(n:ℤ) + 6 =
      2*((15*Entry_1_6_1.backwardTriangular n + 17*n + 3 : ℕ) : ℤ) := by
    push_cast; nlinarith [hbt]
  rw [e451_alt_negSucc 15 11 0 (15*Entry_1_6_1.backwardTriangular n + 17*n + 2) q n h1,
    e451_alt_nat 15 19 6 (15*Entry_1_6_1.backwardTriangular n + 17*n + 3) q n h2]
  rw [show 15*Entry_1_6_1.backwardTriangular n + 17*n + 3 =
      (15*Entry_1_6_1.backwardTriangular n + 17*n + 2) + 1 by ring, pow_succ]
  ring

/-- `S1 + S2 = T1 + T2`. -/
lemma e451_C7 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 q n) + (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 q n) =
      (∑' n : ℕ, e451_T1 q n) + (∑' n : ℕ, e451_T2 q n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have e1 : (∑' n : ℕ, ch04FiniteDenTerm 2 3 0 (0:ℂ) n) = ch04FiniteDenTerm 2 3 0 0 0 :=
      tsum_eq_single 0 (fun n hn => by
        rw [ch04FiniteDenTerm, e451_alt_at_zero 5 3 0 (by norm_num) (by norm_num) le_rfl n hn,
          zero_div])
    have e2 : (∑' n : ℕ, ch04FiniteDenTerm 3 7 2 (0:ℂ) n) = ch04FiniteDenTerm 3 7 2 0 0 :=
      tsum_eq_single 0 (fun n hn => by
        rw [ch04FiniteDenTerm, e451_alt_at_zero 5 7 2 (by norm_num) (by norm_num) (by norm_num)
          n hn, zero_div])
    have e3 : (∑' n : ℕ, e451_T1 (0:ℂ) n) = e451_T1 0 0 :=
      tsum_eq_single 0 (fun n hn => by
        unfold e451_T1
        rw [e451_alt_at_zero 15 7 0 (by norm_num) (by norm_num) le_rfl n hn, zero_mul])
    have e4 : (∑' n : ℕ, e451_T2 (0:ℂ) n) = e451_T2 0 0 :=
      tsum_eq_single 0 (fun n hn => by
        unfold e451_T2
        rw [e451_alt_at_zero 15 13 2 (by norm_num) (by norm_num) (by norm_num) n hn, zero_mul])
    rw [e1, e2, e3, e4]
    norm_num [ch04FiniteDenTerm, ch04AlternatingTerm, qPoch, e451_T1, e451_T2]
  · rw [e451_C4a q hq hq0, e451_C4b q hq hq0]
    have hT1 : (∑' n : ℕ, e451_T1 q n) =
        ∑' n : ℕ, (ch04AlternatingTerm 15 7 0 q (n:ℤ) + ch04AlternatingTerm 15 23 8 q (n:ℤ)) :=
      tsum_congr (fun n => by
        unfold e451_T1
        rw [mul_add, mul_one, e451_C7_t1 q n])
    have hT2 : (∑' n : ℕ, e451_T2 q n) =
        ∑' n : ℕ, (ch04AlternatingTerm 15 13 2 q (n:ℤ) + ch04AlternatingTerm 15 17 4 q (n:ℤ)) :=
      tsum_congr (fun n => by
        unfold e451_T2
        rw [mul_add, mul_one, e451_C7_t2 q n])
    rw [hT1, hT2,
      (e451_C5a q hq).tsum_add (e451_C5c q hq),
      (e451_C5b q hq).tsum_add (e451_C5d q hq),
      (e451_C5a q hq).tsum_add (e451_C5d q hq),
      (e451_C5b q hq).tsum_add (e451_C5c q hq)]
    ring

end
end RamanujanLostNotebook.PartI


