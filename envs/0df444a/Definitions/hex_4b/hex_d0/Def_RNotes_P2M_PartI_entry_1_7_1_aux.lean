-- Prove2me | Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
-- name    : RNotes_P2M_PartI_entry_1_7_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T01:37:40.289466+00:00
-- url     : https://prove2.me/theorems/4bd07fdb-8ea3-5a9e-9dd3-2d8f69365932
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_aux of the rnote repository at b83cd870.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_fd.hex_81.Def_RNotes_PartI_Chapter01_SecondIdentity
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.7.1 (p01)

Route: `.goedel/route-1_7_1.md`, full lemma list `.goedel/gpt/a-1_7_1.md`.
Lemmas 1-27; the node file `entry_1_7_1_p01.lean` does 28-34.
-/
namespace RamanujanLostNotebook.PartI

/-- Lemma 2: the platform q-Pochhammer symbol is rnote's `qPochhammerInfinity`. -/
theorem p71_qPochInf_eq (a Q : ℂ) :
    qPochInf a Q = RNotes.qPochhammerInfinity a Q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- Lemma 3: the platform Ramanujan theta is rnote's `ramanujanTheta`. -/
theorem p71_ramanujanTheta_eq (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := by
  simp [ramanujanTheta, RNotes.ramanujanTheta, RNotes.ramanujanThetaTerm,
    RNotes.thetaForwardExponent, RNotes.thetaBackwardExponent]

/-- Lemma 4: the platform `thetaPhi` is rnote's `f(z,z)`. -/
theorem p71_thetaPhi_eq (z : ℂ) :
    thetaPhi z = RNotes.ramanujanTheta z z := by
  unfold thetaPhi RNotes.ramanujanTheta RNotes.ramanujanThetaTerm
  apply tsum_congr
  intro n
  rw [← pow_add]
  congr 1
  have hsq : (RNotes.thetaForwardExponent n : ℤ) + RNotes.thetaBackwardExponent n = n ^ 2 := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
    nlinarith [RNotes.two_mul_thetaForwardInteger n, RNotes.two_mul_thetaBackwardInteger n]
  have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    simpa only [pow_two] using (Int.natAbs_mul_self (a := n))
  exact_mod_cast (hn.trans hsq.symm)

/-- Lemma 1 (part): `‖q‖ < 1` and `q ≠ 0` from `q = exp t`, `t.re < 0`. -/
theorem p71_disk_data (t : ℂ) (ht : t.re < 0) :
    let q : ℂ := Complex.exp t
    q ≠ 0 ∧ ‖q‖ < 1 ∧ ∀ k : ℕ, 0 < k → q ^ k ≠ 0 ∧ ‖q ^ k‖ < 1 := by
  let q : ℂ := Complex.exp t
  have hq0 : q ≠ 0 := Complex.exp_ne_zero t
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  refine ⟨hq0, hq, ?_⟩
  intro k hk
  constructor
  · exact pow_ne_zero k hq0
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (ne_of_gt hk)

/-- Lemma 1 (part): exponential identities. -/
theorem p71_exp_nat (t : ℂ) (n : ℕ) :
    Complex.exp ((n : ℂ) * t) = (Complex.exp t) ^ n := by
  rw [Complex.exp_nat_mul]

/-- Lemma 1 (part): `exp(t/5)^5 = exp t` and `exp(t/5)^4 = exp(4t/5)`. -/
theorem p71_r_pow_five (t : ℂ) :
    (Complex.exp (t / 5)) ^ 5 = Complex.exp t := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem p71_r_pow_four (t : ℂ) :
    (Complex.exp (t / 5)) ^ 4 = Complex.exp (4 * t / 5) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Lemma 5: summability of `f(q^a, q^b)` and `f(-q^a, -q^b)`. -/
theorem p71_thetaSummable_pos (q : ℂ) (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    RNotes.ThetaSummable (q ^ a) (q ^ b) := by
  apply RNotes.thetaSummable_of_norm_mul_lt_one
  rw [← pow_add, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

theorem p71_thetaSummable_neg (q : ℂ) (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    RNotes.ThetaSummable (-(q ^ a)) (-(q ^ b)) := by
  apply RNotes.thetaSummable_of_norm_mul_lt_one
  rw [neg_mul_neg, ← pow_add, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

/-- Lemma 5: summability of a product of two theta terms on `ℤ × ℤ`. -/
theorem p71_productSummable (q : ℂ) (hq : ‖q‖ < 1) (a b c d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Summable (fun p : ℤ × ℤ =>
      RNotes.ramanujanThetaTerm (q ^ a) (q ^ b) p.1 *
        RNotes.ramanujanThetaTerm (q ^ c) (q ^ d) p.2) :=
  summable_mul_of_summable_norm
    (p71_thetaSummable_pos q hq a b ha hb).norm
    (p71_thetaSummable_pos q hq c d hc hd).norm

/-! ## Lemma 6: the triangular-exponent addition identities -/

theorem p71_F_add (u v : ℤ) :
    (RNotes.thetaForwardExponent (u + v) : ℤ) =
      (RNotes.thetaForwardExponent u : ℤ) + (RNotes.thetaForwardExponent v : ℤ) + u * v := by
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardExponent_cast,
    RNotes.thetaForwardExponent_cast]
  nlinarith [RNotes.two_mul_thetaForwardInteger u,
    RNotes.two_mul_thetaForwardInteger v,
    RNotes.two_mul_thetaForwardInteger (u + v)]

theorem p71_B_add (u v : ℤ) :
    (RNotes.thetaBackwardExponent (u + v) : ℤ) =
      (RNotes.thetaBackwardExponent u : ℤ) + (RNotes.thetaBackwardExponent v : ℤ) + u * v := by
  rw [RNotes.thetaBackwardExponent_cast, RNotes.thetaBackwardExponent_cast,
    RNotes.thetaBackwardExponent_cast]
  nlinarith [RNotes.two_mul_thetaBackwardInteger u,
    RNotes.two_mul_thetaBackwardInteger v,
    RNotes.two_mul_thetaBackwardInteger (u + v)]

theorem p71_F_sub (u v : ℤ) :
    (RNotes.thetaForwardExponent (u - v) : ℤ) =
      (RNotes.thetaForwardExponent u : ℤ) + (RNotes.thetaBackwardExponent v : ℤ) - u * v := by
  rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardExponent_cast,
    RNotes.thetaBackwardExponent_cast]
  have h := RNotes.thetaForwardInteger_add u (-v)
  rw [show u + -v = u - v by ring] at h
  rw [show (-v) * (-v + 1) / 2 = RNotes.thetaForwardInteger (-v) by rfl,
    RNotes.thetaForwardInteger_neg v] at h
  nlinarith [h]

theorem p71_B_sub (u v : ℤ) :
    (RNotes.thetaBackwardExponent (u - v) : ℤ) =
      (RNotes.thetaBackwardExponent u : ℤ) + (RNotes.thetaForwardExponent v : ℤ) - u * v := by
  rw [RNotes.thetaBackwardExponent_cast, RNotes.thetaBackwardExponent_cast,
    RNotes.thetaForwardExponent_cast]
  have h := RNotes.thetaBackwardInteger_add u (-v)
  rw [show u + -v = u - v by ring] at h
  rw [show (-v) * (-v - 1) / 2 = RNotes.thetaBackwardInteger (-v) by rfl,
    RNotes.thetaBackwardInteger_neg v] at h
  nlinarith [h]

/-! ## Lemma 7: the sign of a simultaneous parameter negation -/

theorem p71_F_add_B (n : ℤ) :
    RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n = n.natAbs ^ 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
  have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    rw [Nat.cast_pow, pow_two, ← Nat.cast_mul, Int.natAbs_mul_self, pow_two]
  rw [hn]
  nlinarith [RNotes.two_mul_thetaForwardInteger n, RNotes.two_mul_thetaBackwardInteger n]

theorem p71_negOne_pow_sq (n : ℤ) :
    (-1 : ℂ) ^ (n.natAbs ^ 2) = (-1 : ℂ) ^ n.natAbs := by
  apply neg_one_pow_congr
  rw [Nat.even_pow]
  simp

theorem p71_term_neg (a b : ℂ) (n : ℤ) :
    RNotes.ramanujanThetaTerm (-a) (-b) n =
      (-1 : ℂ) ^ n.natAbs * RNotes.ramanujanThetaTerm a b n := by
  rw [RNotes.ramanujanThetaTerm, RNotes.ramanujanThetaTerm]
  have ha : (-a) ^ RNotes.thetaForwardExponent n =
      (-1 : ℂ) ^ RNotes.thetaForwardExponent n * a ^ RNotes.thetaForwardExponent n := by
    rw [show -a = (-1 : ℂ) * a by ring, mul_pow]
  have hb : (-b) ^ RNotes.thetaBackwardExponent n =
      (-1 : ℂ) ^ RNotes.thetaBackwardExponent n * b ^ RNotes.thetaBackwardExponent n := by
    rw [show -b = (-1 : ℂ) * b by ring, mul_pow]
  rw [ha, hb]
  have hFB := p71_F_add_B n
  calc
    (-1 : ℂ) ^ RNotes.thetaForwardExponent n * a ^ RNotes.thetaForwardExponent n *
        ((-1 : ℂ) ^ RNotes.thetaBackwardExponent n * b ^ RNotes.thetaBackwardExponent n)
        = ((-1 : ℂ) ^ RNotes.thetaForwardExponent n *
            (-1 : ℂ) ^ RNotes.thetaBackwardExponent n) *
            (a ^ RNotes.thetaForwardExponent n * b ^ RNotes.thetaBackwardExponent n) := by ring
    _ = (-1 : ℂ) ^ (RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n) *
            (a ^ RNotes.thetaForwardExponent n * b ^ RNotes.thetaBackwardExponent n) := by
          rw [← pow_add]
    _ = (-1 : ℂ) ^ (n.natAbs ^ 2) *
            (a ^ RNotes.thetaForwardExponent n * b ^ RNotes.thetaBackwardExponent n) := by
          rw [hFB]
    _ = (-1 : ℂ) ^ n.natAbs *
            (a ^ RNotes.thetaForwardExponent n * b ^ RNotes.thetaBackwardExponent n) := by
          rw [p71_negOne_pow_sq]

theorem p71_one_add_eps_even (k : ℤ) (h : 2 ∣ k) :
    1 + (-1 : ℂ) ^ k.natAbs = 2 := by
  have hEven : Even k.natAbs := by
    rw [Int.natAbs_even, even_iff_two_dvd]
    exact h
  rw [hEven.neg_one_pow]
  norm_num

theorem p71_one_add_eps_odd (k : ℤ) (h : ¬ 2 ∣ k) :
    1 + (-1 : ℂ) ^ k.natAbs = 0 := by
  have hOdd : ¬ Even k.natAbs := by
    intro he
    exact h (even_iff_two_dvd.mp (Int.natAbs_even.mp he))
  have hneg : (-1 : ℂ) ^ k.natAbs = -1 := by
    rw [neg_one_pow_eq_ite]
    simp [hOdd]
  rw [hneg]
  norm_num

theorem p71_eps_mul (m n : ℤ) :
    (-1 : ℂ) ^ m.natAbs * (-1 : ℂ) ^ n.natAbs =
      (-1 : ℂ) ^ (m + n).natAbs := by
  rw [← pow_add]
  apply neg_one_pow_congr
  rw [Nat.even_add, Int.natAbs_even, Int.natAbs_even, Int.natAbs_even, Int.even_add]

/-! ## Lemma 8: product of two theta series as a double series -/

theorem p71_product_expand (a b c d : ℂ)
    (hf : RNotes.ThetaSummable a b) (hg : RNotes.ThetaSummable c d) :
    RNotes.ramanujanTheta a b * RNotes.ramanujanTheta c d =
      ∑' p : ℤ × ℤ, RNotes.ramanujanThetaTerm a b p.1 *
        RNotes.ramanujanThetaTerm c d p.2 := by
  have hfg := summable_mul_of_summable_norm hf.norm hg.norm
  rw [RNotes.ramanujanTheta, RNotes.ramanujanTheta, hf.tsum_mul_tsum hg hfg]

/-! ## Product splitting and Jacobi triple product instances -/

theorem p71_normPow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : 0 < n) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn.ne'

theorem p71_finSplit (a t : ℂ) (d n : ℕ) :
    RNotes.Upstream.finiteQPoch a t (d * n) =
      ∏ r ∈ Finset.range d, RNotes.Upstream.finiteQPoch (a * t ^ r) (t ^ d) n := by
  simp only [RNotes.finiteQPoch_eq_prod_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show d * (n + 1) = d * n + d by ring, Finset.prod_range_add, ih]
    simp only [Finset.prod_range_succ, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun r _ => by rw [pow_add, ← pow_mul]; ring

theorem p71_split (a t : ℂ) (ht : ‖t‖ < 1) (d : ℕ) (hd : 0 < d) :
    RNotes.qPochhammerInfinity a t =
      ∏ r ∈ Finset.range d, RNotes.qPochhammerInfinity (a * t ^ r) (t ^ d) := by
  have htd := p71_normPow t ht d hd
  have hsub : Filter.Tendsto (fun n : ℕ => d * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by show n ≤ d * n; nlinarith) Filter.tendsto_id
  refine tendsto_nhds_unique ((RNotes.tendsto_finiteQPoch_atTop a t ht).comp hsub) ?_
  exact (tendsto_finsetProd (Finset.range d) fun r _ =>
    RNotes.tendsto_finiteQPoch_atTop (a * t ^ r) (t ^ d) htd).congr
      fun n => (p71_finSplit a t d n).symm

theorem p71_splitPow (q : ℂ) (hq : ‖q‖ < 1) (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    RNotes.qPochhammerInfinity (q ^ a) (q ^ b) =
      ∏ r ∈ Finset.range d, RNotes.qPochhammerInfinity (q ^ (a + b * r)) (q ^ (b * d)) := by
  rw [p71_split _ _ (p71_normPow q hq b hb) d hd]
  simp only [← pow_mul, ← pow_add]

theorem p71_negSplit (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    RNotes.qPochhammerInfinity (-(q ^ j)) (q ^ 5) =
      RNotes.qPochhammerInfinity (-(q ^ j)) (q ^ 10) *
        RNotes.qPochhammerInfinity (-(q ^ (j + 5))) (q ^ 10) := by
  rw [p71_split _ _ (p71_normPow q hq 5 (by norm_num)) 2 (by norm_num)]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    pow_one, neg_mul, ← pow_add, ← pow_mul, Nat.reduceMul, Nat.add_zero]

theorem p71_negAtom (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    RNotes.qPochhammerInfinity (-(q ^ j)) (q ^ 10) *
        (RNotes.qPochhammerInfinity (q ^ j) (q ^ 20) *
          RNotes.qPochhammerInfinity (q ^ (j + 10)) (q ^ 20)) =
      RNotes.qPochhammerInfinity (q ^ (2 * j)) (q ^ 20) := by
  have h10 := p71_normPow q hq 10 (by norm_num)
  have hmn := RNotes.qPochhammerInfinity_mul_neg (q ^ j) (q ^ 10) h10
  rw [RNotes.qPochhammerInfinity_even_odd (q ^ j) (q ^ 10) h10] at hmn
  rw [show (q ^ j) ^ 2 = q ^ (2 * j) by ring, show (q ^ 10) ^ 2 = q ^ 20 by ring,
    show q ^ j * q ^ 10 = q ^ (j + 10) by ring] at hmn
  linear_combination hmn

theorem p71_jtpNeg (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i j : ℕ) (hij : 0 < i + j) :
    RNotes.ramanujanTheta (-(q ^ i)) (-(q ^ j)) =
      RNotes.qPochhammerInfinity (q ^ i) (q ^ (i + j)) *
        RNotes.qPochhammerInfinity (q ^ j) (q ^ (i + j)) *
          RNotes.qPochhammerInfinity (q ^ (i + j)) (q ^ (i + j)) := by
  rw [RNotes.ramanujanTheta_eq_thetaProduct _ _ (neg_ne_zero.2 (pow_ne_zero _ hq0))
    (neg_ne_zero.2 (pow_ne_zero _ hq0))
    (by rw [neg_mul_neg, ← pow_add]; exact p71_normPow q hq _ hij)]
  simp only [RNotes.ramanujanThetaProduct, neg_neg, neg_mul_neg, ← pow_add]

theorem p71_jtpPos (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (i j : ℕ) (hij : 0 < i + j) :
    RNotes.ramanujanTheta (q ^ i) (q ^ j) =
      RNotes.qPochhammerInfinity (-(q ^ i)) (q ^ (i + j)) *
        RNotes.qPochhammerInfinity (-(q ^ j)) (q ^ (i + j)) *
          RNotes.qPochhammerInfinity (q ^ (i + j)) (q ^ (i + j)) := by
  rw [RNotes.ramanujanTheta_eq_thetaProduct _ _ (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)
    (by rw [← pow_add]; exact p71_normPow q hq _ hij)]
  simp only [RNotes.ramanujanThetaProduct, ← pow_add]

theorem p71_even_add_int {a b : ℤ} (ha : Even a) (hb : Even b) : Even (a + b) := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  exact ⟨x + y, by ring⟩

/-! ## The term transport under the lattice map -/

open RNotes in
theorem p71_transport (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (habcd : a * b = c * d) (u v : ℤ) :
    ramanujanThetaTerm a b (u + v) * ramanujanThetaTerm c d (u - v) =
      ramanujanThetaTerm (a * c) (b * d) u * ramanujanThetaTerm (a * d) (b * c) v := by
  have two : (2 : ℤ) ≠ 0 := by norm_num
  have eF1 : thetaForwardInteger (u + v) = thetaForwardInteger u + thetaForwardInteger v + u * v :=
    mul_left_cancel₀ two (by linear_combination two_mul_thetaForwardInteger (u + v) -
      two_mul_thetaForwardInteger u - two_mul_thetaForwardInteger v)
  have eB1 : thetaBackwardInteger (u + v) = thetaBackwardInteger u + thetaBackwardInteger v + u * v :=
    mul_left_cancel₀ two (by linear_combination two_mul_thetaBackwardInteger (u + v) -
      two_mul_thetaBackwardInteger u - two_mul_thetaBackwardInteger v)
  have eF2 : thetaForwardInteger (u - v) = thetaForwardInteger u + thetaBackwardInteger v - u * v :=
    mul_left_cancel₀ two (by linear_combination two_mul_thetaForwardInteger (u - v) -
      two_mul_thetaForwardInteger u - two_mul_thetaBackwardInteger v)
  have eB2 : thetaBackwardInteger (u - v) = thetaBackwardInteger u + thetaForwardInteger v - u * v :=
    mul_left_cancel₀ two (by linear_combination two_mul_thetaBackwardInteger (u - v) -
      two_mul_thetaBackwardInteger u - two_mul_thetaForwardInteger v)
  have hk : a ^ (u * v) * b ^ (u * v) / (c ^ (u * v) * d ^ (u * v)) = 1 := by
    rw [← mul_zpow, ← mul_zpow, habcd, div_self (zpow_ne_zero _ (mul_ne_zero hc hd))]
  simp only [ramanujanThetaTerm, ← zpow_natCast, mul_zpow, thetaForwardExponent_cast,
    thetaBackwardExponent_cast, eF1, eB1, eF2, eB2, zpow_add₀ ha, zpow_add₀ hb,
    zpow_add₀ hc, zpow_add₀ hd, zpow_sub₀ hc, zpow_sub₀ hd]
  linear_combination (a ^ thetaForwardInteger u * a ^ thetaForwardInteger v *
    b ^ thetaBackwardInteger u * b ^ thetaBackwardInteger v * c ^ thetaForwardInteger u *
    c ^ thetaBackwardInteger v * d ^ thetaBackwardInteger u * d ^ thetaForwardInteger v) * hk

/-! ## Reindexing by the even-sum sublattice -/

/-- The lattice map `(u,v) ↦ (u+v,u-v)` onto the even-sum sublattice. -/
def p71_sigma : ℤ × ℤ ≃ {p : ℤ × ℤ // 2 ∣ p.1 + p.2} where
  toFun p := ⟨(p.1 + p.2, p.1 - p.2), by
    refine ⟨p.1, ?_⟩
    ring⟩
  invFun p := ((p.1.1 + p.1.2) / 2, (p.1.1 - p.1.2) / 2)
  left_inv p := by
    obtain ⟨u, v⟩ := p
    change (((u + v) + (u - v)) / 2, ((u + v) - (u - v)) / 2) = (u, v)
    rw [show (u + v) + (u - v) = 2 * u by ring,
      show (u + v) - (u - v) = 2 * v by ring,
      Int.mul_ediv_cancel_left u (by norm_num),
      Int.mul_ediv_cancel_left v (by norm_num)]
  right_inv p := by
    obtain ⟨⟨m, n⟩, hmn⟩ := p
    obtain ⟨k, hk⟩ := hmn
    have hdiv1 : (m + n) / 2 = k := by
      rw [hk]
      exact Int.mul_ediv_cancel_left k (by norm_num)
    have hdiv2 : (m - n) / 2 = k - n := by
      have hmn' : m - n = 2 * (k - n) := by omega
      rw [hmn']
      exact Int.mul_ediv_cancel_left (k - n) (by norm_num)
    apply Subtype.ext
    show ((m + n) / 2 + (m - n) / 2, (m + n) / 2 - (m - n) / 2) = (m, n)
    rw [hdiv1, hdiv2]
    ext <;> omega

/-- Summing a function that vanishes off the even-sum sublattice, reindexed by the lattice map. -/
theorem p71_tsum_even (G : ℤ × ℤ → ℂ)
    (hG : ∀ p : ℤ × ℤ, ¬ 2 ∣ p.1 + p.2 → G p = 0) :
    (∑' p, G p) = ∑' x : ℤ × ℤ, G (x.1 + x.2, x.1 - x.2) := by
  have hsupp : Function.support G ⊆ {p : ℤ × ℤ | 2 ∣ p.1 + p.2} := by
    intro p hp
    rw [Function.mem_support] at hp
    rw [Set.mem_setOf_eq]
    by_contra h
    exact hp (hG p h)
  have h1 : (∑' p, G p) = ∑' p : {p : ℤ × ℤ // 2 ∣ p.1 + p.2}, G p.1 :=
    (tsum_subtype_eq_of_support_subset hsupp).symm
  have h2 : (∑' p : {p : ℤ × ℤ // 2 ∣ p.1 + p.2}, G p.1)
      = ∑' x : ℤ × ℤ, G (p71_sigma x).1 :=
    (p71_sigma.tsum_eq (fun p : {p : ℤ × ℤ // 2 ∣ p.1 + p.2} => G p.1)).symm
  rw [h1, h2]
  apply tsum_congr
  intro x
  rfl

/-! ## The Schroeter parity formula -/

open RNotes in
theorem p71_schroeter (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (habcd : a * b = c * d) (hab : ‖a * b‖ < 1) :
    RNotes.ramanujanTheta a b * RNotes.ramanujanTheta c d +
        RNotes.ramanujanTheta (-a) (-b) * RNotes.ramanujanTheta (-c) (-d) =
      2 * RNotes.ramanujanTheta (a * c) (b * d) * RNotes.ramanujanTheta (a * d) (b * c) := by
  have hcd : ‖c * d‖ < 1 := by rw [← habcd]; exact hab
  have hsq : ‖a * b * (c * d)‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hab hcd.le
  have s1 := thetaSummable_of_norm_mul_lt_one a b hab
  have s2 := thetaSummable_of_norm_mul_lt_one c d hcd
  have s3 := thetaSummable_of_norm_mul_lt_one (-a) (-b) (by rwa [neg_mul_neg])
  have s4 := thetaSummable_of_norm_mul_lt_one (-c) (-d) (by rwa [neg_mul_neg])
  have s5 := thetaSummable_of_norm_mul_lt_one (a * c) (b * d)
    (by rwa [show a * c * (b * d) = a * b * (c * d) by ring])
  have s6 := thetaSummable_of_norm_mul_lt_one (a * d) (b * c)
    (by rwa [show a * d * (b * c) = a * b * (c * d) by ring])
  have h12 := summable_mul_of_summable_norm s1.norm s2.norm
  have h34 := summable_mul_of_summable_norm s3.norm s4.norm
  have hneg : ∀ (x y : ℂ) (n : ℤ), ramanujanThetaTerm (-x) (-y) n =
      (if Even n then 1 else -1) * ramanujanThetaTerm x y n := by
    intro x y n
    have e : thetaForwardExponent n + thetaBackwardExponent n = n.natAbs ^ 2 := by
      have hs2 : ((thetaForwardExponent n : ℕ) : ℤ) + thetaBackwardExponent n = n ^ 2 := by
        rw [thetaForwardExponent_cast, thetaBackwardExponent_cast]
        nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
      have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
        simpa only [pow_two] using (Int.natAbs_mul_self (a := n))
      exact_mod_cast hs2.trans hn.symm
    have hs : (-1 : ℂ) ^ thetaForwardExponent n * (-1) ^ thetaBackwardExponent n =
        if Even n then 1 else -1 := by
      rw [← pow_add, e]
      split_ifs with h
      · exact (Nat.even_pow.2 ⟨Int.natAbs_even.2 h, two_ne_zero⟩).neg_one_pow
      · exact (Int.natAbs_odd.2 (Int.not_even_iff_odd.1 h)).pow.neg_one_pow
    rw [← hs]; simp only [ramanujanThetaTerm, neg_pow x, neg_pow y]; ring
  let G : ℤ × ℤ → ℂ := fun p => if Even (p.1 + p.2) then
      2 * (ramanujanThetaTerm a b p.1 * ramanujanThetaTerm c d p.2) else 0
  have hGzero : ∀ p : ℤ × ℤ, ¬ 2 ∣ p.1 + p.2 → G p = 0 := by
    intro p h
    dsimp [G]
    rw [if_neg]
    exact fun he => h (even_iff_two_dvd.mp he)
  have hpt : ∀ p : ℤ × ℤ, ramanujanThetaTerm a b p.1 * ramanujanThetaTerm c d p.2 +
      ramanujanThetaTerm (-a) (-b) p.1 * ramanujanThetaTerm (-c) (-d) p.2 = G p := by
    intro p
    rw [hneg, hneg]
    dsimp [G]
    rcases Int.even_or_odd p.1 with h1 | h1 <;> rcases Int.even_or_odd p.2 with h2 | h2
    · rw [if_pos (p71_even_add_int h1 h2), if_pos h1, if_pos h2]; ring
    · rw [if_neg (Int.not_even_iff_odd.2 (h1.add_odd h2)), if_pos h1,
        if_neg (Int.not_even_iff_odd.2 h2)]; ring
    · rw [if_neg (Int.not_even_iff_odd.2 (h1.add_even h2)),
        if_neg (Int.not_even_iff_odd.2 h1), if_pos h2]; ring
    · rw [if_pos (Odd.add_odd h1 h2), if_neg (Int.not_even_iff_odd.2 h1),
        if_neg (Int.not_even_iff_odd.2 h2)]; ring
  calc _ = (∑' p : ℤ × ℤ, ramanujanThetaTerm a b p.1 * ramanujanThetaTerm c d p.2) +
        ∑' p : ℤ × ℤ, ramanujanThetaTerm (-a) (-b) p.1 * ramanujanThetaTerm (-c) (-d) p.2 := by
        rw [← Summable.tsum_mul_tsum s1 s2 h12, ← Summable.tsum_mul_tsum s3 s4 h34]; rfl
    _ = ∑' p, G p := by rw [← Summable.tsum_add h12 h34]; exact tsum_congr hpt
    _ = ∑' x : ℤ × ℤ, G (x.1 + x.2, x.1 - x.2) := p71_tsum_even G hGzero
    _ = ∑' x : ℤ × ℤ, 2 * ramanujanThetaTerm (a * c) (b * d) x.1 *
          ramanujanThetaTerm (a * d) (b * c) x.2 := by
        refine tsum_congr fun x => ?_
        dsimp [G]
        rw [if_pos (show Even (x.1 + x.2 + (x.1 - x.2)) from ⟨x.1, by ring⟩),
          p71_transport a b c d ha hb hc hd habcd]
        ring
    _ = _ := SecondIdentity.weightedProduct 2 _ _ _ _ s5 s6

end RamanujanLostNotebook.PartI


