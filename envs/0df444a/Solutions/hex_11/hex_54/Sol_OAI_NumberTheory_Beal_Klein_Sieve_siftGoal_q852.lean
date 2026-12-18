-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Klein.Sieve.siftGoal_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:45:30.159824+00:00
-- url     : https://prove2.me/submissions/9bf63d69-5a1e-49a8-b332-df1e5ec388f5

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010

section
-- module Solutions.OAIQ852BL.Beal_Pair_SieveProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair

/-! ## Bit operations -/

theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q)%q = k%q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

/-! ## Power-residue masks -/

variable {i j Z : ℕ} {y : ℤ}

/-! ## Sieve and exact tests -/

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

/-- A bit present through all masks survives sifting. -/
theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩

theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start+k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start+w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w+(k-w) = k := by omega
      have hm' : (m >>> w).testBit (k-w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'

/-! ## Direct sieve -/

end OAI.NumberTheory.Beal.Pair
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveCommonProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness lemmas for `SieveCommon.lean` -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

theorem tile_bit {period width mask i : ℕ} (hp : 0 < period) (hi : i < width)
    (hb : mask.testBit (i%period)) :
    (tile period width mask).testBit i := by
  rw [tile, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, testBit_low hi⟩
  have hi' : i < period * (width/period + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div width period
    have := Nat.mod_lt width hp
    omega
  have hw : mask &&& low period < 2^period := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [low_eq]
    have := Nat.two_pow_pos period
    omega
  rw [copies_bit hp hw hi', Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hb, testBit_low (Nat.mod_lt i hp)⟩

theorem bits_bit {n i : ℕ} {f : ℕ → Bool} (hi : i < n) (h : f i) :
    (bits n f).testBit i := by
  unfold bits
  apply unionBit hi
  rw [h, Bool.cond_true]
  change (1 <<< i).testBit i = true
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

theorem memo_eq (f : ℕ → ℕ) (i : ℕ) : memo f i = f i := rfl

theorem loop_ok {n i : ℕ} {f : ℕ → Bool} (h : loop n f) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (loop n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he ▸ h.2
    exact ih h.1 (by omega)

theorem tasks_ok {α : Type} {check : α → Bool} {l : List α} (h : tasks check l)
    {a : α} (ha : a ∈ l) : check a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    change check b = true ∧ tasks check l at h
    rcases List.mem_cons.mp ha with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem cast_res {p : ℕ} (hp : 0 < p) (x : ℤ) : (residue p x : ZMod p) = x := by
  have h : (residue p x : ℤ) = x % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  simpa using congrArg (fun v : ℤ => (v : ZMod p)) h

theorem ifPower_ok {d depth y : ℕ} {x : ℤ} {k : ℕ → Bool}
    (h : ifPower d depth x k) (hd : d ≠ 0) (he : (y : ℤ)^d = x) :
    k y := by
  have h0 : ¬ x < 0 := by rw [← he]; exact not_lt_of_ge (pow_nonneg (by omega) _)
  have hn : y^d = x.toNat := by
    rw [← he, ← Nat.cast_pow, Int.toNat_natCast]
  unfold ifPower at h
  dsimp only at h
  generalize bisect d _ depth 0 = a at h
  simp [h0, ← hn] at h
  rcases h with ⟨ha,hk⟩ | ⟨h₁,h₂⟩
  · exact (Nat.pow_left_inj hd).mp ha ▸ hk
  · rcases le_or_gt y a with hy | hy
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₁).elim
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₂).elim

end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveSyzygy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sieve the syzygy

Our small-invariant box contains about 850 million choices of (q,h,t).
At fixed (q,h), we take a row of 262144 bits for the full t range.

* Apply the local masks mod 4,5,9.
* Test whether the syzygy RHS is a square modulo each sieve modulus p.
* Compute integer square roots for any survivors; look up the results
  in the candidate/exception tables.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

namespace Syzygy

/-! ### Local masks -/

/-! ### Square sieve -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem cell_eq : cell = cellSlow := by delta Add.add AndOp.and BEq.beq Bool.casesOn CommMonoid.toMonoid Decidable.casesOn Decidable.decide HAdd.hAdd HAnd.hAnd HMod.hMod HMul.hMul HPow.hPow HShiftRight.hShiftRight Mod.mod Monoid.toNPow Mul.mul NPow.npow NPow.toPow Nat.decEq Nat.decEq.match_1 Nat.instAndOp Nat.instCommMonoid Nat.instMod Nat.instMonoid Nat.instShiftRight Nat.testBit NatPow.pow Not OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.cell OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.cellSlow OAI.NumberTheory.Beal.Klein.Sieve.Syzygy.poly OAI.NumberTheory.Beal.Klein.Sieve.bits OAI.NumberTheory.Beal.Pair.unionBits OfNat.ofNat Pow.pow ShiftRight.shiftRight bne inferInstance instAddNat instBEqOfDecidableEq instDecidableEqNat instHAdd instHAndOfAndOp instHMod instHMul instHPow instHShiftRightOfShiftRight instMulNat instNatPowNat instOfNatNat instPowNat; (try dsimp only); try rfl

/-! ### Candidate lookup

Rightmost leaf of each left subtree serves as a pivot. No correctness of
the key order or uniqueness is needed; test for equality at the leaf.
-/

/-! ### Run -/

end Syzygy
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveSyzygyProof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Soundness of the syzygy sieve -/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
open OAI.NumberTheory.Beal.Pair

variable {q h t j : ℤ}

private theorem residue_eq {p : ℕ} {x y : ℤ} (he : (x : ZMod p) = y) :
    residue p x = residue p y :=
  congrArg Int.toNat ((ZMod.intCast_eq_intCast_iff x y p).mp he)

private theorem local_bit {n k mask i : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hi : i < width) (hm : maskTest n k mask q h (tval i)) :
    (localRow n k mask q h).testBit i := by
  have hh : residue n (residue n h) = residue n h :=
    residue_eq (by rw [Int.cast_natCast, cast_res hn])
  have ht : residue k (tval (i%k)) = residue k (tval i) :=
    residue_eq (by simp [tval])
  rw [localRow, memo_eq]
  apply tile_bit hk hi
  apply bits_bit (Nat.mod_lt i hk)
  rw [maskTest, hh, ht]
  exact hm

private theorem initial_bit {i : ℕ} (hi : i < width)
    (ha : allowed q h (tval i)) : (initial q h).testBit i := by
  simp only [initial, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact local_bit (by decide) (by decide) hi ha.1
  · exact local_bit (by decide) (by decide) hi ha.2.1
  · exact local_bit (by decide) (by decide) hi ha.2.2

private theorem square_bit {p a : ℕ} (hp : 0 < p)
    (he : (a : ZMod p) = (j : ZMod p)^2) : (squares p).testBit (a%p) := by
  have : NeZero p := ⟨hp.ne'⟩
  let r := (j : ZMod p).val
  have hr : r < p := ZMod.val_lt _
  have hr' : (r : ZMod p) = j := ZMod.natCast_zmod_val _
  have h : a%p = r^2 % p := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast, he, Nat.cast_pow, hr']
  unfold squares
  apply unionBit hr
  rw [h, Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

private theorem row_bit {p i : ℕ} (hp : 0 < p) (hi : i < width)
    (he : j^2 = InvData.rhs q h (tval i)) : (row p q h).testBit i := by
  rw [row, memo_eq]
  apply tile_bit hp hi
  rw [cell_eq]
  unfold cellSlow
  apply bits_bit (Nat.mod_lt i hp)
  apply square_bit (j := j) hp
  rw [← Int.cast_pow, he]
  simp [poly, cast_res hp, InvData.rhs, tval, sub_eq_add_neg]

private theorem sieve_bit {i : ℕ} (hi : i < width) (ha : allowed q h (tval i))
    (he : j^2 = InvData.rhs q h (tval i)) : (sieve q h).testBit i := by
  unfold sieve
  apply sift_bit _ (initial_bit hi ha)
  intro p _
  exact row_bit (by omega) hi he

private theorem lookup_ok {a : InvData ℤ} {t : Tree (InvData ℤ)}
    (hl : lookup a t) : a ∈ t := by
  change t.has a
  induction t with
  | leaf b =>
    change decide (a = b) = true at hl
    rw [Tree.has]
    exact of_decide_eq_true hl
  | node l r il ir =>
    change (if key a ≤ pivot l then lookup a l else lookup a r) = true at hl
    rw [Tree.has]
    split at hl
    · exact .inl (il hl)
    · exact .inr (ir hl)

private theorem known_ok {a : InvData ℤ} (hk : known a) :
    a ∈ candidates ∨ a ∈ exceptions := by
  rw [known, Bool.or_eq_true, decide_eq_true_eq] at hk
  exact hk.imp_left lookup_ok

theorem sound (hr : Run) : SiftGoal := by
  rintro ⟨q,h,t,j⟩
  dsimp only
  intro hq hh ht₀ ht₁ hj he ha

  have hc : checkRow q h = true := by
    let k := (q+6).toNat
    let l := (h+124).toNat
    have hk : k ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hl : l < 249 := by omega
    unfold Run at hr
    have hr' := tasks_ok hr hk
    unfold checkQ at hr'
    have hr'' := loop_ok hr' hl
    rw [show (k : ℤ) - 6 = q by omega, show (l : ℤ) - 124 = h by omega] at hr''
    exact hr''

  obtain ⟨i,hi,rfl⟩ : ∃ i < width, tval i = t :=
    ⟨(t+163840).toNat, by unfold width; omega, by unfold tval; omega⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k : ℤ) = j :=
    ⟨j.toNat, Int.toNat_of_nonneg hj⟩
  have hb := sieve_bit hi ha he
  unfold checkRow at hc
  have hp := allBits_ok hc hb
  rw [zero_add] at hp
  unfold exactTest at hp
  exact known_ok (ifPower_ok hp (by decide) he)

end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_SieveVerifySyzygy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Verification by kernel reduction, task by task. -/

namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy

set_option Elab.async false
set_option maxHeartbeats 0

theorem verified : Run := by
  repeat' apply And.intro
  all_goals
    first
    | apply True.intro
    | decide +kernel

end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Sieve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The syzygy sieve and box sieve for (3,4,7)

-/

namespace OAI.NumberTheory.Beal.Klein.Sieve

theorem siftGoal_q852_oai : SiftGoal := Syzygy.sound Syzygy.verified

end OAI.NumberTheory.Beal.Klein.Sieve
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Klein.Sieve.siftGoal_q852_oai := @OAI.NumberTheory.Beal.Klein.Sieve.siftGoal_q852_oai
