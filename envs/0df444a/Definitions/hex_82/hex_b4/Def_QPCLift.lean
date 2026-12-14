-- Prove2me | Definitions.hex_82.hex_b4.Def_QPCLift
-- name    : QPCLift
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:40:42.612885+00:00
-- url     : https://prove2.me/theorems/82b49233-c4ca-5f21-a205-7789f7969035
-- title:
--   From comparison channels to rational Choi data
-- statement:
--   A channel pair with classical input determines a flagged channel and a half-erasure auxiliary channel. Rational arithmetic on their Choi data gives an effective description, with dilution controlling the private capacity.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Dilution, Positivity.Candidate, Positivity.ChoiCompiler, Positivity.ExactTable, Positivity.Classical.

import Definitions.hex_5c.hex_4a.Def_QPCFlags
import Definitions.hex_42.hex_9c.Def_QPCMemory
import Definitions.hex_95.hex_05.Def_QPCRates
import Definitions.hex_35.hex_5c.Def_QPCSearch

/- Positivity.Dilution -/
section
/-!
# A uniform private rate bound

The receiver and environment retain the same memory marginal. Discarding
the receiver can lose at most twice the logarithm of its dimension in
Holevo information, while discarding the environment cannot increase it.
The resulting bound on the difference is independent of the memory.

A uniform bound on one use sums over a tensor power. A helper with
nonpositive difference contributes no additional term.
-/

noncomputable section
namespace CapacityPositivity.Dilution
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels FlagEntropy StateEnsembles RegularizedHolevo
open DeterministicCatalogue Telescoping

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [Fintype L] [DecidableEq L]

private def asQIT (s : Signals I) : QIT.Ensemble (Fin s.size) I where
  probs i := ⟨s.weight i, s.weight_nonneg i⟩
  weights_sum := by
    apply NNReal.eq
    erw [NNReal.coe_sum, NNReal.coe_one]
    exact s.weight_sum
  states i := toState (s.state i)

private theorem info_bits (N : KrausChannel I O K) (s : Signals I) :
    info N s = (asQIT (post N s)).holevoInformation * Real.log 2 := by
  have ha : (asQIT (post N s)).averageState = toState (imageEnsemble N s).average :=
    QIT.State.ext rfl
  rw [info, Ensemble.information, QIT.Ensemble.holevoInformation, ha, sub_mul,
    toState_entropy, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change s.weight i * (N.output (s.state i)).vonNeumann =
    s.weight i * (toState (N.output (s.state i))).vonNeumann * Real.log 2
  rw [mul_assoc, toState_entropy]

private theorem marginal_kept (N : KrausChannel I O K) (s : Signals (I × L)) :
    (asQIT (post (N.tensor (keep L)) s)).marginalBipartiteB =
      (asQIT s).marginalBipartiteB := by
  refine congrArg (QIT.Ensemble.mk (asQIT s).probs (asQIT s).weights_sum) ?_
  funext i
  apply QIT.State.ext
  exact (partialTraceA_tensor_map N (keep L) (s.state i).matrix).trans
    (KrausChannel.identity_map _)

private theorem marginal_info_le {X : Type} [Fintype X] [DecidableEq X]
    (A : QIT.Ensemble X (O × L)) :
    A.marginalBipartiteB.holevoInformation ≤ A.holevoInformation := by
  have h := QIT.State.conditionalEntropy_concave A
  simp only [QIT.State.conditionalEntropy_eq, mul_sub, Finset.sum_sub_distrib] at h
  simp only [QIT.Ensemble.holevoInformation, QIT.Ensemble.marginalBipartiteB_averageState]
  dsimp only [QIT.Ensemble.marginalBipartiteB]
  linarith only [h]

variable [DecidableEq K]

/-- The dimension penalty only involves the receiver. The information
already in the memory cancels from the comparison. -/
theorem difference_le (N : KrausChannel I O K) (s : Signals (I × L)) :
    difference N s ≤ 2 * Real.log (Fintype.card O) := by
  have hu := holevo_le_marginal_add_two_log_card (asQIT (post (N.tensor (keep L)) s))
  have hl := marginal_info_le (asQIT (post (N.complementary.tensor (keep L)) s))
  rw [marginal_kept] at hu hl
  rw [difference, info_bits, info_bits, ← sub_mul]
  have h := sub_le_iff_le_add'.mpr (hu.trans (add_le_add_left hl _))
  refine (mul_le_mul_of_nonneg_right h Scalar.log_two_pos.le).trans_eq ?_
  rw [QIT.log2, mul_assoc, div_mul_cancel₀ _ Scalar.log_two_pos.ne']

/-- A bound valid for every memory survives arbitrary correlated inputs
to a block of n + 1 copies, with a linear cost. -/
theorem power_le (N : KrausChannel I O K) (c : ℝ)
    (h : ∀ (D : Type) [Fintype D] [DecidableEq D] (s : Signals (I × D)), difference N s ≤ c)
    (n : ℕ) (s : Signals (PositiveTensorIndex I n × L)) :
    difference (positiveTensorPower N n) s ≤ ↑(n + 1 : ℕ) * c := by
  induction n generalizing L with
  | zero => exact (h L s).trans_eq (by simp)
  | succ n ih =>
    refine (tensor_difference (positiveTensorPower N n) N (L := L) s).trans_le ?_
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih _) (h _ _)

/-- An arbitrary nonpositive helper costs no part of the private rate. -/
theorem parallel_le (T R : Channel) (c : ℝ)
    (h : ∀ (L : Type) [Fintype L] [DecidableEq L] (s : Signals (Fin T.input × L)),
      difference T.kraus s ≤ c) (k : Nonpositive R.kraus) :
    (parallel T R).P ≤ c / Real.log 2 := by
  by_contra! hp
  obtain ⟨n, s, hs⟩ := (lt_P_iff _ _).mp hp
  rw [← (regroupParallel T R n).private_eq s, Telescoping.private_eq, tensor_difference,
    mul_comm (c / Real.log 2), mul_assoc, div_mul_cancel₀ _ Scalar.log_two_pos.ne'] at hs
  exact hs.not_ge (add_le_of_le_of_nonpos (power_le T.kraus c h n _) (k.power n _ _))

end CapacityPositivity.Dilution
end
end

/- Positivity.Candidate -/
section
/-!
# The publicly diluted candidate channel

The two compared dilations have a common square output shape after
padding. A second flag selects either the fair comparison channel or
a copy of the input basis. Its probability scales the conditional
difference exactly. We retain explicit indices for the Choi compiler.
-/

noncomputable section
namespace CapacityPositivity.Candidate
open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles
open CapacityPositivity.Telescoping CapacityPositivity.Balanced Comparison
open scoped Matrix

section Copy
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def copyInto (e : I ↪ O) : KrausChannel I O O where
  kraus k := Matrix.of fun b i => if e i = k ∧ e i = b then 1 else 0
  complete := by
    ext i j : 1
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, ite_and, apply_ite (starRingEnd ℂ), e.injective.eq_iff, eq_comm]

theorem copy_symmetric (e : I ↪ O) : (copyInto e).complementary = copyInto e := by
  apply KrausChannel.ext
  funext k
  ext b i : 1
  simp only [copyInto, KrausChannel.complementary, Matrix.of_apply, and_comm]

omit [DecidableEq O] in
theorem unit_entry {E : Type} [Fintype E] (T : KrausChannel I O E) (i j : I) (x y : O) :
    T.map (Matrix.single i j 1) x y = ∑ k, T.kraus k x i * star (T.kraus k y j) := by
  simp [KrausChannel.map, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, ite_and]

theorem copy_entry (e : I ↪ O) (i j : I) (x y : O) :
    (copyInto e).map (Matrix.single i j 1) x y =
      if i = j ∧ e i = x ∧ e i = y then 1 else 0 := by
  rw [unit_entry, Finset.sum_eq_single_of_mem (e i) (Finset.mem_univ _)]
  · by_cases h : i = j
    · subst j
      by_cases h : e i = x <;> simp [copyInto, h]
    · simp [copyInto, h, e.injective.eq_iff, Ne.symm h]
  · intro k _ h
    simp [copyInto, Ne.symm h]

end Copy

variable {d z : ℕ} (M N : KrausChannel (Fin d) (Fin z) (Fin z))
    (hd : 0 < d) (hz : d ≤ z) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)

def into (hz : d ≤ z) : Fin d ↪ Bool × Fin z :=
  ⟨fun i => (false, i.castLE hz), fun _ _ h =>
    Fin.ext (congrArg (fun p : Bool × Fin z => p.2.val) h)⟩

abbrev Side (z : ℕ) := Bool × Bool × Fin z

def branch : KrausChannel (Fin d) (Side z) (Side z) :=
  flagged (binaryFlag a ha) (fun f => if f then mix M N else copyInto (into hz))

def index (z : ℕ) : Side z ≃ Fin (2 * (2 * z)) :=
  (finTwoEquiv.symm.prodCongr ((finTwoEquiv.symm.prodCongr (Equiv.refl _)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def physical : Channel where
  input := d
  output := 2 * (2 * z)
  env := 2 * (2 * z)
  input_pos := hd
  output_pos := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (hd.trans_le hz))
  kraus := ((branch M N hz a ha).reindex (Equiv.refl _) (index z)).reindexKraus (index z)

def labels : Relabel (physical M N hd hz a ha).kraus (branch M N hz a ha) where
  input := Equiv.refl (Fin d)
  output := (index z).symm
  env := (index z).symm
  eq _ _ _ := rfl

abbrev helperChannel := Helper.asChannel Helper.helper

def candidate := parallel (physical M N hd hz a ha) helperChannel

theorem scale {L : Type} [Fintype L] [DecidableEq L] (s : Signals (Fin d × L)) :
    difference (physical M N hd hz a ha).kraus s = a * difference (mix M N) s := by
  let r : Relabel (keep L) (keep L) := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩
  have h := info_relabel ((labels M N hd hz a ha).tensor r) s
  have k := info_relabel ((labels M N hd hz a ha).compl.tensor r) s
  have x : difference (physical M N hd hz a ha).kraus s = difference (branch M N hz a ha) s :=
    congrArg₂ (· - ·) h k
  rw [x, difference, branch, flagged_complementary, info_with_memory, info_with_memory]
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, copy_symmetric, binaryFlag,
    difference]
  ring

theorem reflects : Reflects M N (physical M N hd hz a ha) := by
  intro L _ _ s h
  change 0 < difference (physical M N hd hz a ha).kraus s at h
  rw [scale M N hd hz a ha s] at h
  exact ⟨s, rfl, pos_of_mul_pos_right h ha.1⟩

theorem zero (h : Ordered M N) :
    (candidate M N hd hz a ha).P = 0 ∧ (candidate M N hd hz a ha).Q = 0 :=
  ordered_zero M N _ (reflects M N hd hz a ha) h

theorem early (n : ℕ) (hp : 0 < (candidate M N hd hz a ha).p n) :
    Violation M N (2 * (2 * (2 * z)) ^ (2 * (n+1))) := by
  have hpz := hd.trans_le hz
  apply early_violation M N _ (reflects M N hd hz a ha) n (2 * (2 * z)) _ _ le_rfl le_rfl _ hp
  · simpa using hd
  · rw [Fintype.card_fin]
    omega
  · omega

theorem private_bound :
    (candidate M N hd hz a ha).P ≤ a * (2 * Real.log (2 * (z : ℝ))) / Real.log 2 := by
  refine Dilution.parallel_le (physical M N hd hz a ha) helperChannel
    (a * (2 * Real.log (2 * (z : ℝ)))) ?_ (nonpositive_symmetric Helper.helper_symmetric)
  intro L _ _ s
  rw [scale M N hd hz a ha s]
  refine mul_le_mul_of_nonneg_left ?_ ha.1
  simpa using Dilution.difference_le (mix M N) s

end CapacityPositivity.Candidate
end
end

/- Positivity.ChoiCompiler -/
section
/-!
# Arithmetic for the public comparison channel

The receiver table consists of four square blocks. The transmission
branch has two blocks for the fair choice, one ordinary Gram contraction
and one with interchanged output and environment. The fallback copies
the basis and occupies only one block. Everything is computed with signed
fractions, including the rational probability used to limit the rate.
-/

namespace CapacityPositivity.Compiler
open Noncomputability

/-- Choosing t sufficiently large makes the bound uniform in the dilation size z. -/
def weight (t z : ℕ) : Fraction := (1,0,t*z)

def rest (t z : ℕ) : Fraction := (t*z,0,t*z)

def halfWeight (t z : ℕ) : Fraction := (weight t z).times (1,0,1)

/-- The environment index is the row index of a Gram table. -/
def amplitude (w : GramCode) (o : ℕ) (swap : Bool) (k i x : ℕ) : Fraction :=
  if swap then (if k < o then w.value x i k else (0,0,0))
  else (if x < o then w.value k i x else (0,0,0))

def contract (w : GramCode) (o : ℕ) (swap : Bool) (i x j y n : ℕ) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0)
    (fun k acc => acc.plus ((amplitude w o swap k i x).times (amplitude w o swap k j y))) n

theorem contract_rat (w : GramCode) (o : ℕ) (swap : Bool) (i x j y n : ℕ) :
    (contract w o swap i x j y n).rat =
      ∑ k : Fin n, (amplitude w o swap k i x).rat * (amplitude w o swap k j y).rat := by
  induction n with
  | zero => simp [contract, Fraction.rat]
  | succ n ih =>
    have add (u v : Fraction) : (u.plus v).rat = u.rat + v.rat := by
      exact_mod_cast (show ((u.plus v).rat : ℝ) = (u.rat : ℝ) + v.rat from u.val_plus v)
    rw [Fin.sum_univ_castSucc, show contract w o swap i x j y (n+1) =
      (contract w o swap i x j y n).plus
        ((amplitude w o swap n i x).times (amplitude w o swap n j y)) from rfl,
      add, Fraction.rat_times, ih]
    rfl

def entry (t z o : ℕ) (u v : GramCode) (i x j y : ℕ) : Fraction :=
  if x / z = y / z then
    if x / z = 3 then
      (halfWeight t z).times (contract u o false i (x % z) j (y % z) z)
    else if x / z = 2 then
      (halfWeight t z).times (contract v o true i (x % z) j (y % z) z)
    else if x / z = 0 ∧ i = j ∧ i = x % z ∧ i = y % z then rest t z
    else (0,0,0)
  else (0,0,0)

def code (t z d o : ℕ) (u v : GramCode) : MatrixCode :=
  MatrixCode.pack d (2 * (2 * z)) (entry t z o u v)

section
open Primrec
variable {α : Type} [Primcodable α]

theorem amplitude_rec {w : α → GramCode} {o k i x : α → ℕ} (swap : Bool)
    (hw : Primrec w) (ho : Primrec o) (hk : Primrec k) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => amplitude (w a) (o a) swap (k a) (i a) (x a) := by
  cases swap <;> simp only [amplitude, Bool.false_eq_true, if_false, if_true]
  · exact Primrec.ite (nat_lt.comp hx ho) (GramCode.value_rec hw hk hi hx) (const _)
  · exact Primrec.ite (nat_lt.comp hk ho) (GramCode.value_rec hw hx hi hk) (const _)

theorem contract_rec {w : α → GramCode} {o i x j y n : α → ℕ} (swap : Bool)
    (hw : Primrec w) (ho : Primrec o) (hi : Primrec i) (hx : Primrec x) (hj : Primrec j)
    (hy : Primrec y) (hn : Primrec n) :
    Primrec fun a => contract (w a) (o a) swap (i a) (x a) (j a) (y a) (n a) :=
  nat_rec' (β := Fraction) (h := fun a v => Fraction.plus v.2
    ((amplitude (w a) (o a) swap v.1 (i a) (x a)).times
      (amplitude (w a) (o a) swap v.1 (j a) (y a)))) hn (const (0,0,0))
    (Fraction.plus_rec.comp (snd.comp snd) (Fraction.times_rec.comp
      (amplitude_rec swap (hw.comp fst) (ho.comp fst) (fst.comp snd) (hi.comp fst) (hx.comp fst))
      (amplitude_rec swap (hw.comp fst) (ho.comp fst) (fst.comp snd) (hj.comp fst) (hy.comp fst)))).to₂

theorem entry_rec {t z o i x j y : α → ℕ} {u v : α → GramCode}
    (ht : Primrec t) (hz : Primrec z) (ho : Primrec o) (hu : Primrec u) (hv : Primrec v)
    (hi : Primrec i) (hx : Primrec x) (hj : Primrec j) (hy : Primrec y) :
    Primrec fun a => entry (t a) (z a) (o a) (u a) (v a) (i a) (x a) (j a) (y a) := by
  have mul := nat_mul.comp ht hz
  have hr : Primrec (fun a => rest (t a) (z a)) := mul.pair ((const 0).pair mul)
  have hw : Primrec (fun a => weight (t a) (z a)) := (const 1).pair ((const 0).pair mul)
  have hh := Fraction.times_rec.comp hw (const (1,0,1))
  have q := nat_div.comp hx hz
  have xx := nat_mod.comp hx hz
  have yy := nat_mod.comp hy hz
  exact Primrec.ite (Primrec.eq.comp q (nat_div.comp hy hz))
    (Primrec.ite (Primrec.eq.comp q (const 3))
      (Fraction.times_rec.comp hh (contract_rec false hu ho hi xx hj yy hz))
      (Primrec.ite (Primrec.eq.comp q (const 2))
        (Fraction.times_rec.comp hh (contract_rec true hv ho hi xx hj yy hz))
        (Primrec.ite ((Primrec.eq.comp q (const 0)).and ((Primrec.eq.comp hi hj).and
          ((Primrec.eq.comp hi xx).and (Primrec.eq.comp hi yy)))) hr (const (0,0,0)))))
    (const (0,0,0))

theorem code_rec {t z d o : α → ℕ} {u v : α → GramCode}
    (ht : Primrec t) (hz : Primrec z) (hd : Primrec d) (ho : Primrec o)
    (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => code (t a) (z a) (d a) (o a) (u a) (v a) := by
  refine MatrixCode.pack_rec hd (nat_mul.comp (const 2) (nat_mul.comp (const 2) hz)) ?_
  have f : Primrec fun a : (((α × ℕ) × ℕ) × ℕ) × ℕ => a.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  exact entry_rec (ht.comp f) (hz.comp f) (ho.comp f) (hu.comp f) (hv.comp f)
    (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd

end
end CapacityPositivity.Compiler
end

/- Positivity.ExactTable -/
section
/-!
# Correctness of the rational table for the public comparison

The two flags are the leading binary digits of each output index.
A code entry contains the rational branch probability times a Gram
contraction. No square root must be supplied by the description.
-/

noncomputable section
namespace CapacityPositivity.Compiler
open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels
open CapacityPositivity.Candidate CapacityPositivity.Balanced

variable {d z : ℕ} (M N : KrausChannel (Fin d) (Fin z) (Fin z))
    (hd : 0 < d) (hz : d ≤ z) (t o : ℕ) (u v : GramCode)

theorem weight_val : (weight t z).val = 1 / ((t : ℝ) * z + 1) := by
  simp [Fraction.val_eq, weight]

theorem weight_pos : 0 < (weight t z).val := by rw [weight_val]; positivity

theorem weight_mem : (weight t z).val ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨(weight_pos _).le, ?_⟩
  rw [weight_val, div_le_one (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

private theorem rest_cast :
    ((rest t z).rat : ℂ) = ((1 - (weight t z).val : ℝ) : ℂ) := by
  rw [← Complex.ofReal_ratCast, ← Fraction.val, weight_val, Fraction.val_eq]
  simp only [rest, Nat.cast_mul, Nat.cast_zero, sub_zero]
  congr 1
  field_simp
  ring

private theorem half_cast :
    ((halfWeight t z).rat : ℂ) = ((weight t z).val : ℂ) * ((1/2 : ℝ) : ℂ) := by
  rw [halfWeight, Fraction.rat_times, Rat.cast_mul]
  rw [Fraction.val, Complex.ofReal_ratCast]
  congr 1
  norm_num [Fraction.rat]

def Represents (T : KrausChannel (Fin d) (Fin z) (Fin z)) (w : GramCode)
    (o : ℕ) (swap : Bool) : Prop :=
  ∀ k x i, T.kraus k x i = ((amplitude w o swap k i x).rat : ℂ)

theorem unit_contract (swap : Bool) (h : Represents M u o swap)
    (i j : Fin d) (x y : Fin z) :
    M.map (Matrix.single i j 1) x y = ((contract u o swap i x j y z).rat : ℂ) := by
  rw [unit_entry, contract_rat, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [h k x i, h k y j]

def level (b c : Bool) : ℕ := (if c then 1 else 0) + 2 * (if b then 1 else 0)

theorem index_eq (b c : Bool) (x : Fin z) :
    (index z (b,c,x)).val = x.val + z * level b c := by
  change x.val + z * (finTwoEquiv.symm c).val + (2 * z) * (finTwoEquiv.symm b).val = _
  cases b <;> cases c <;>
    simp [level, show (finTwoEquiv.symm false).val = 0 from rfl,
      show (finTwoEquiv.symm true).val = 1 from rfl] <;> ring

theorem index_div (b c : Bool) (x : Fin z) :
    (index z (b,c,x)).val / z = level b c := by
  rw [index_eq, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt), Nat.div_eq_of_lt x.isLt,
    zero_add]

theorem index_mod (b c : Bool) (x : Fin z) :
    (index z (b,c,x)).val % z = x.val := by
  rw [index_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

theorem branch_entry (hM : Represents M u o false) (hN : Represents N.complementary v o true)
    (i j : Fin d) (x y : Side z) :
    (branch M N hz (weight t z).val (weight_mem t)).map (Matrix.single i j 1) x y =
      ((entry t z o u v i (index z x) j (index z y)).rat : ℂ) := by
  obtain ⟨b,c,x⟩ := x
  obtain ⟨e,f,y⟩ := y
  have zero : (Fraction.rat (0,0,0) : ℂ) = 0 := by simp [Fraction.rat]
  have m := unit_contract M o u false hM i j x y
  have n := unit_contract N.complementary o v true hN i j x y
  have test (g : Bool) (r : Fin z) :
      into hz i = (g,r) ↔ false = g ∧ i.val = r.val := by
    change (false,i.castLE hz) = (g,r) ↔ _
    simp [Fin.ext_iff]
  have q : i = j ↔ i.val = j.val := Fin.ext_iff
  rw [entry, index_div, index_div, index_mod, index_mod, Candidate.branch, flagged_entry]
  cases b <;> cases e <;> cases c <;> cases f <;>
    simp [level, binaryFlag, mix, flagged_entry, half, copy_entry, test, q, m, n, zero,
      Fraction.rat_times, half_cast, mul_assoc]
  · split_ifs <;> simp_all
    rw [rest_cast, Complex.ofReal_sub, Complex.ofReal_one]
  · norm_num

theorem exact_table (hM : Represents M u o false) (hN : Represents N.complementary v o true) :
    Encodes (code t z d o u v) (physical M N hd hz (weight t z).val (weight_mem t)) := by
  refine ⟨fun i x j y => entry t z o u v i x j y, MatrixCode.pack_eq _ _ _, ?_⟩
  change ∀ (i : Fin d) (x : Fin (2 * (2 * z))) (j : Fin d) (y : Fin (2 * (2 * z))),
    (physical M N hd hz (weight t z).val (weight_mem t)).choi (i,x) (j,y) =
      ((entry t z o u v i x j y).rat : ℂ)
  intro i x j y
  let B := Candidate.branch M N hz (weight t z).val (weight_mem t)
  let e := index z
  change ((B.reindex (Equiv.refl _) e).reindexKraus e).map
    (Matrix.single i j 1) x y = _
  have he (X : Matrix (Fin d) (Fin d) ℂ) :
      (B.reindex (Equiv.refl _) e).map X = Matrix.reindex e e (B.map X) :=
    B.reindex_map (Equiv.refl _) e X
  rw [KrausChannel.reindexKraus_map, he, Matrix.reindex_apply]
  have h := branch_entry M N hz t o u v hM hN i j (e.symm x) (e.symm y)
  change B.map _ _ _ = ((entry _ _ _ _ _ _ (e (e.symm x)) _ (e (e.symm y))).rat : ℂ) at h
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact h

end CapacityPositivity.Compiler
end
end

/- Positivity.Classical -/
section
/-!
# The environment of a channel with a classical input

If a channel kills the off-diagonal matrix units, copying the basis
label before applying the channel leaves its receiver map unchanged.
In this dilation the environment has a separate register for the label.
On a block diagonal input its entropy is the input entropy plus the
mean output entropy on basis states. This linear correction cancels in
the Holevo information, even with a correlated memory.
-/

noncomputable section
namespace CapacityPositivity.ClassicalCopy

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
open Telescoping
open scoped Matrix Kronecker

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

/-- The receiver map depends only on the input diagonal. -/
def Kills (M : KrausChannel I O K) : Prop :=
  ∀ i j : I, i ≠ j → M.map (Matrix.single i j 1) = 0

/-- The input label is classical. Each memory block may be arbitrary. -/
def Diag (ρ : DensityMatrix (I × L)) : Prop :=
  ∀ i j : I, i ≠ j → ∀ l u : L, ρ.matrix (i,l) (j,u) = 0

def basis (i : I) : DensityMatrix I :=
  pureState (fun j => if i = j then 1 else 0) (by simp [apply_ite Complex.normSq])

theorem basis_matrix (i : I) : (basis i).matrix = Matrix.single i i 1 := by
  ext a b : 1
  by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp [basis, pureState, Matrix.vecMulVec_apply, Matrix.single_apply, ha, hb]

omit [DecidableEq O] [DecidableEq K] in
theorem copied_map (M : KrausChannel I O K) (hM : Kills M) (X : Matrix I I ℂ) :
    (M.comp (copyBasis I)).map X = M.map X := by
  apply Channel.map_eq_of_units
  intro i j
  rw [KrausChannel.comp_map, copyBasis_map]
  by_cases hij : i = j
  · subst j
    congr 1
    ext a b : 1
    by_cases hab : a = b
    · simp [hab]
    · have h : ¬(i = a ∧ i = b) := fun he => hab (he.1.symm.trans he.2)
      simp [Matrix.single_apply, hab, h]
  · have hz : Matrix.diagonal (fun a => Matrix.single i j (1 : ℂ) a a) = 0 := by
      ext a b : 1
      have h : ¬(i = a ∧ j = a) := fun he => hij (he.1.trans he.2.symm)
      simp [Matrix.diagonal_apply, Matrix.single_apply, h]
    rw [hz, KrausChannel.map_zero, hM i j hij]

private theorem copied_entropy (M : KrausChannel I O K) (hM : Kills M) (ρ : DensityMatrix (I × L)) :
    ((M.complementary.tensor (keep L)).output ρ).vonNeumann =
      (((M.comp (copyBasis I)).complementary.tensor (keep L)).output ρ).vonNeumann := by
  rw [← Split.side_entropy, ← Split.side_entropy]
  apply congrArg DensityMatrix.vonNeumann
  apply DensityMatrix.ext
  ext ⟨a,l⟩ ⟨b,u⟩ : 1
  rw [KrausChannel.output_matrix, KrausChannel.output_matrix, Split.map_entry, Split.map_entry,
    copied_map M hM]

omit [DecidableEq O] [DecidableEq K] in
private theorem copied_entry (M : KrausChannel I O K) (X : Matrix I I ℂ) (i j : I) (k r : K) :
    (M.comp (copyBasis I)).complementary.map X (i,k) (j,r) =
      X i j * M.complementary.map (Matrix.single i j 1) k r := by
  rw [KrausChannel.complementary_map_entry, KrausChannel.complementary_map_entry]
  change (M.kraus k * Matrix.single i i (1 : ℂ) * X * (M.kraus r * Matrix.single j j (1 : ℂ))ᴴ).trace = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
    Matrix.mul_assoc (M.kraus k), ← Matrix.mul_assoc _ (Matrix.single j j (1 : ℂ)),
    Matrix.mul_assoc (M.kraus k), Matrix.single_mul_mul_single, one_mul, mul_one]
  have hs : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private def swapped (ρ : DensityMatrix (I × L)) := ρ.reindex (Equiv.prodComm I L)

private theorem weight (ρ : DensityMatrix (I × L)) (i : I) :
    outcome (swapped ρ) i = (∑ l, ρ.matrix (i,l) (i,l)).re := rfl

private theorem input_entropy [Nonempty L] (ρ : DensityMatrix (I × L)) (hρ : Diag ρ) :
    ρ.vonNeumann = shannon (outcome (swapped ρ)) +
      ∑ i, outcome (swapped ρ) i * (given (swapped ρ) i).vonNeumann := by
  apply FlagEntropy.entropy_of_flags _ (outcome_nonneg _) (outcome_sum _) (given (swapped ρ))
  · exact fun i l u => (outcome_given (swapped ρ) i l u).symm
  · exact hρ

omit [DecidableEq O] in
private theorem flagged_entropy [Nonempty L] (M : KrausChannel I O K)
    (ρ : DensityMatrix (I × L)) (hρ : Diag ρ) :
    (((M.comp (copyBasis I)).complementary.tensor (keep L)).output ρ).vonNeumann =
      shannon (outcome (swapped ρ)) + ∑ i, outcome (swapped ρ) i *
        ((M.complementary.output (basis i)).tensor (given (swapped ρ) i)).vonNeumann := by
  rw [← DensityMatrix.reindex_entropy _ (Equiv.prodAssoc I K L)]
  apply FlagEntropy.entropy_of_flags _ (outcome_nonneg _) (outcome_sum _)
    (fun i => (M.complementary.output (basis i)).tensor (given (swapped ρ) i))
  · rintro i ⟨k,l⟩ ⟨r,u⟩
    change ((M.comp (copyBasis I)).complementary.tensor (keep L)).map ρ.matrix ((i,k),l) ((i,r),u) =
      (outcome (swapped ρ) i : ℂ) *
        (M.complementary.map (basis i).matrix k r * (given (swapped ρ) i).matrix l u)
    rw [Split.map_entry, copied_entry, Matrix.submatrix_apply, basis_matrix, mul_left_comm,
      outcome_given, mul_comm]
    rfl
  · rintro i j hij ⟨k,l⟩ ⟨r,u⟩
    change ((M.comp (copyBasis I)).complementary.tensor (keep L)).map ρ.matrix ((i,k),l) ((j,r),u) = 0
    rw [Split.map_entry, copied_entry, Matrix.submatrix_apply, hρ i j hij, zero_mul]

/-- A single environment's entropy is the input entropy plus a linear
functional of the classical probabilities. -/
theorem entropy_eq (M : KrausChannel I O K) (hM : Kills M) (ρ : DensityMatrix (I × L))
    (hρ : Diag ρ) :
    ((M.complementary.tensor (keep L)).output ρ).vonNeumann =
      ρ.vonNeumann + ∑ i, (∑ l, ρ.matrix (i,l) (i,l)).re * (M.output (basis i)).vonNeumann := by
  have : Nonempty L := by
    by_contra h
    let _ : IsEmpty L := not_nonempty_iff.mp h
    have hn := ρ.normalized
    simp [Matrix.trace] at hn
  have hb (i : I) : (M.complementary.output (basis i)).vonNeumann =
      (M.output (basis i)).vonNeumann := (M.pure_output_complementary_entropy_eq _ _).symm
  rw [copied_entropy M hM, flagged_entropy M ρ hρ, input_entropy ρ hρ]
  simp only [DensityMatrix.tensor_entropy, hb, mul_add, Finset.sum_add_distrib, weight]
  ring

theorem entropy_sub (M : KrausChannel I O K) (N : KrausChannel I K O) (hM : Kills M)
    (hN : Kills N) (ρ : DensityMatrix (I × L)) (hρ : Diag ρ) :
    ((M.complementary.tensor (keep L)).output ρ).vonNeumann -
      ((N.complementary.tensor (keep L)).output ρ).vonNeumann =
    ∑ i, (∑ l, ρ.matrix (i,l) (i,l)).re *
      ((M.output (basis i)).vonNeumann - (N.output (basis i)).vonNeumann) := by
  rw [entropy_eq M hM ρ hρ, entropy_eq N hN ρ hρ, add_sub_add_left_eq_sub]
  simp only [mul_sub, Finset.sum_sub_distrib]



/-- Classical block structure is preserved under averaging. -/
theorem diag_average (s : Signals (I × L)) (hs : ∀ x, Diag (s.state x)) : Diag s.average := by
  intro i j hij l u
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun x _ => by rw [hs x i j hij, mul_zero]

/-- Trace out the memory without changing the signal law. -/
def discard (s : Signals (I × L)) : Signals I where
  size := s.size
  weight := s.weight
  weight_nonneg := s.weight_nonneg
  weight_sum := s.weight_sum
  state x := discardRight (s.state x)
  state_mem _ := Set.mem_univ _

theorem discard_average (s : Signals (I × L)) : (discard s).average = discardRight s.average := by
  apply DensityMatrix.ext
  ext i j : 1
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, discard, discardRight_entry, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem mean_weight (s : Signals (I × L)) (i : I) :
    (∑ l, s.average.matrix (i,l) (i,l)).re =
      ∑ x, s.weight x * (∑ l, (s.state x).matrix (i,l) (i,l)).re := by
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- For a classical input, the environment retains all the input Holevo information. -/
theorem info_retained (M : KrausChannel I O K) (hM : Kills M) (s : Signals (I × L))
    (hs : ∀ x, Diag (s.state x)) :
    info (M.complementary.tensor (keep L)) s = s.information := by
  let T := M.complementary.tensor (keep L)
  rw [info, Ensemble.information, average_image, Ensemble.information]
  change (T.output s.average).vonNeumann - (∑ x, s.weight x * (T.output (s.state x)).vonNeumann)
    = s.average.vonNeumann - ∑ x, s.weight x * (s.state x).vonNeumann
  unfold T
  simp only [entropy_eq M hM _ (diag_average s hs), fun x => entropy_eq M hM _ (hs x),
    mean_weight, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i x => s.weight x * ((∑ l, (s.state x).matrix (i,l) (i,l)).re *
      (M.output (basis i)).vonNeumann))]
  ring

theorem info_eq (M : KrausChannel I O K) (N : KrausChannel I K O) (hM : Kills M) (hN : Kills N)
    (s : Signals (I × L)) (hs : ∀ x, Diag (s.state x)) :
    info (M.complementary.tensor (keep L)) s = info (N.complementary.tensor (keep L)) s := by
  rw [info_retained M hM s hs, info_retained N hN s hs]

private def adjoinUnit (M : KrausChannel I O K) : Relabel M (M.tensor (keep Unit)) where
  input := (Equiv.prodUnique I Unit).symm
  output := (Equiv.prodUnique O Unit).symm
  env := (Equiv.prodUnique K Unit).symm
  eq k o i := by
    change M.kraus k o i = M.kraus k o i * (1 : Matrix Unit Unit ℂ) () ()
    simp

theorem info_discard_eq (M : KrausChannel I O K) (N : KrausChannel I K O) (hM : Kills M)
    (hN : Kills N) (s : Signals (I × L)) (hs : ∀ x, Diag (s.state x)) :
    info M.complementary (discard s) = info N.complementary (discard s) := by
  rw [info_relabel (adjoinUnit M.complementary), info_relabel (adjoinUnit N.complementary)]
  refine info_eq M N hM hN (move (Equiv.prodUnique I Unit).symm (discard s)) ?_
  intro x i j hij l u
  change (discardRight (s.state x)).matrix i j = 0
  rw [discardRight_entry]
  exact Finset.sum_eq_zero fun _ _ => hs x i j hij _ _

end CapacityPositivity.ClassicalCopy
end
end

/- Positivity.Production -/
section
/-!
# Compiling a pair of classical-input channels

For a computably described family, choose both rational Gram tables
effectively. Although the dilations are chosen independently, their
common row count is fixed by the two dimensions in the input code.
The comparison is unchanged on every finite memory.
-/

noncomputable section
namespace CapacityPositivity.Production
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open CapacityPositivity.Compiler Candidate Comparison

def size (p : Pair) : ℕ := p.input * p.output * 4

theorem wide (p : Pair) : p.input ≤ size p :=
  (Nat.le_mul_of_pos_right p.input p.output_pos).trans (Nat.le_mul_of_pos_right _ (by decide))

abbrev Dilation (p : Pair) := KrausChannel (Fin p.input) (Fin (size p)) (Fin (size p))

/-- The witness is independent of the memory and its state. -/
def Realizes (p : Pair) (t : ℕ) (T : Channel) : Prop :=
  ∃ M N : Dilation p, ClassicalCopy.Kills M ∧ ClassicalCopy.Kills N ∧
    (∀ (L : Type) [Fintype L] [DecidableEq L] (s : Signals (Fin p.input × L)),
      gap M N s = p.advantage s) ∧
    T = candidate M N p.input_pos (wide p) (weight t (size p)).val (weight_mem t)

def Gram (T : Channel) (w : GramCode) : Prop :=
  ∀ i j, T.choi i j = ∑ k, (GramCode.factor T w k i : ℂ) * (GramCode.factor T w k j : ℂ)

theorem realization (p : Pair) (hp : p.ClassicalInput) (t : ℕ) (u v : GramCode)
    (hu : u.1 = size p) (hv : v.1 = size p) (lu : Gram p.first u) (rv : Gram p.second v)
    (r : MatrixCode) (hr : Encodes r helperChannel) :
    ∃ T, Encodes ((code t (size p) p.input p.output u v).tensor r) T ∧ Realizes p t T := by
  obtain ⟨k,u⟩ := u
  obtain ⟨l,v⟩ := v
  change k = size p at hu
  change l = size p at hv
  subst k l
  let U : GramCode := (size p,u)
  let V : GramCode := (size p,v)
  let M : Dilation p := Padded.channel p.first U rfl lu
  let N : Dilation p := Padded.channel p.second V rfl rv
  have hM : Represents M U p.output false := by
    intro k x i
    have h := Padded.entry p.first U rfl lu k x i
    change M.kraus k x i = if x.val < p.output then
      ((GramCode.value U k.val i.val x.val).rat : ℂ) else 0 at h
    rw [h]
    by_cases hx : x.val < p.output <;> simp [hx, amplitude, Fraction.rat]
  have hN : Represents N.complementary V p.output true := by
    intro k x i
    have h := Padded.entry p.second V rfl rv x k i
    change N.complementary.kraus k x i = if k.val < p.output then
      ((GramCode.value V x.val i.val k.val).rat : ℂ) else 0 at h
    rw [h]
    by_cases hk : k.val < p.output <;> simp [hk, amplitude, Fraction.rat]
  refine ⟨_, encodes_parallel (exact_table M N p.input_pos (wide p) t p.output U V hM hN) hr,
    M, N, ?_, ?_, ?_, rfl⟩
  · exact fun i j hij => Padded.kill p.first U rfl lu i j (hp i j hij).1
  · exact fun i j hij => Padded.kill p.second V rfl rv i j (hp i j hij).2
  · intro L _ _ s
    exact congrArg₂ (· - ·) (Padded.info_eq p.first U rfl lu s) (Padded.info_eq p.second V rfl rv s)

variable {α : Type} [Primcodable α]

theorem computable_code (t : ℕ) (x : α → MatrixCode) (u v : α → GramCode)
    (hx : Computable x) (hu : Computable u) (hv : Computable v) :
    Computable (fun a => code t (u a).1 (x a).1 (x a).2.1 (u a) (v a)) := by
  let A := MatrixCode × GramCode × GramCode
  have a : Primrec fun w : A => w.1 := Primrec.fst
  have b : Primrec fun w : A => w.2.1 := Primrec.fst.comp Primrec.snd
  have c : Primrec fun w : A => w.2.2 := Primrec.snd.comp Primrec.snd
  have h := code_rec (Primrec.const t) (Primrec.fst.comp b) (Primrec.fst.comp a)
    (Primrec.fst.comp (Primrec.snd.comp a)) b c
  exact h.to_comp.comp (hx.pair (hu.pair hv))

theorem compile_family (p : α → Pair) (x y : α → MatrixCode)
    (hx : Computable x) (hy : Computable y)
    (h : ∀ a, (p a).ClassicalInput ∧ Encodes (x a) (p a).first ∧ Encodes (y a) (p a).second)
    (t : ℕ) :
    ∃ g : α → MatrixCode, Computable g ∧ ∀ a, ∃ T, Encodes (g a) T ∧ Realizes (p a) t T := by
  obtain ⟨u, hu, lu⟩ := effective_dilation (fun a => (p a).first) x hx (fun a => (h a).2.1)
  obtain ⟨v, hv, rv⟩ := effective_dilation (fun a => (p a).second) y hy (fun a => (h a).2.2)
  obtain ⟨r, hr⟩ := (realRationalChoi_iff helperChannel).mp Helper.helper_rational
  refine ⟨_, (computable_parallel r).comp (computable_code t x u v hx hu hv), fun a => ?_⟩
  rw [(lu a).1, (h a).2.1.dims.1, (h a).2.1.dims.2]
  exact realization (p a) (h a).1 t (u a) (v a) (lu a).1 (rv a).1 (lu a).2 (rv a).2 r hr

variable {p : Pair} {t : ℕ} {T : Channel}

theorem Realizes.early (h : Realizes p t T) (n : ℕ) (hn : 0 < T.p n) :
    p.Witness (p.bound n) := by
  obtain ⟨M,N,_,_,hgap,rfl⟩ := h
  obtain ⟨L,fl,dl,hl,s,hs⟩ := Candidate.early M N p.input_pos (wide p) _ _ n hn
  exact ⟨L,fl,dl,hl,s, (hgap L s) ▸ hs⟩

theorem Realizes.zero (h : Realizes p t T) (hn : ¬p.Violated) : T.P = 0 ∧ T.Q = 0 := by
  obtain ⟨M,N,_,_,hgap,rfl⟩ := h
  apply Candidate.zero
  intro L fl dl s
  rw [hgap L s]
  exact le_of_not_gt fun hp => hn ⟨_,L,fl,dl,le_rfl,s,hp⟩

theorem Realizes.small (h : Realizes p t T) (ε : ℝ) (hε : 0 < ε)
    (ht : 4 ≤ ε * Real.log 2 * (t : ℝ)) : T.P ≤ ε := by
  obtain ⟨M,N,_,_,_,rfl⟩ := h
  refine (private_bound M N p.input_pos (wide p) _ _).trans ?_
  have hz : 0 < (size p : ℝ) := by exact_mod_cast p.input_pos.trans_le (wide p)
  have hl := Real.log_le_sub_one_of_pos (show 0 < 2 * (size p : ℝ) by positivity)
  have hlog := Scalar.log_two_pos
  rw [weight_val, div_le_iff₀ hlog, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith only [hl, mul_le_mul_of_nonneg_right ht hz.le, mul_pos hε hlog]

end CapacityPositivity.Production
end
end

/- Positivity.Erasure -/
section
/-!
# Entropy after one single-excitation encoding

The code is the actual input isometry followed by the tensor power of the
fixed helper. Its two orthogonal output sectors have different dimensions.
Their entropy formula follows by splitting the trace polynomials and
evaluating a half-scaled block using a maximally mixed qubit.
-/

noncomputable section
namespace CapacityPositivity.Erasure

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels RegularizedHolevo
open Helper Telescoping
open Filter Topology
open scoped Matrix Kronecker

section Orthogonal
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

private theorem doubled_sum (X : Matrix A A ℂ) (r : ℕ) :
    entropySum (X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) r = 2 * entropySum X r := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := 1
  have h : 1 - X ⊗ₖ U = (1 - X) ⊗ₖ U := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Matrix.add_kronecker, sub_add_cancel]
    exact Matrix.one_kronecker_one.symm
  have hp (k : ℕ) : (1 - X ⊗ₖ U) ^ k = ((1 - X) ^ k) ⊗ₖ U := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact Matrix.one_kronecker_one.symm
    | succ k ih =>
      rw [pow_succ, ih, h, ← Matrix.mul_kronecker_mul, show U * U = U from Matrix.one_mul _,
        pow_succ]
  change entropySum (X ⊗ₖ U) r = _
  rw [entropySum, entropySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, ← Matrix.mul_kronecker_mul, show U * U = U from Matrix.one_mul _, Matrix.trace_kronecker]
  simp only [U, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
  ring

private theorem half_sum_limit (ρ : DensityMatrix A) :
    Tendsto (entropySum ((1/2 : ℂ) • ρ.matrix)) atTop (𝓝 ((ρ.vonNeumann + Real.log 2) / 2)) := by
  have h := entropySum_tendsto (ρ.tensor (maximallyMixed (Fin 2)))
  have hm : (ρ.tensor (maximallyMixed (Fin 2))).matrix =
      ((1/2 : ℂ) • ρ.matrix) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [DensityMatrix.tensor_matrix, maximallyMixed, Fintype.card_fin, Nat.cast_ofNat,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Matrix.kronecker_smul,
      Matrix.smul_kronecker]
  rw [DensityMatrix.tensor_entropy, maximallyMixed_entropy, Fintype.card_fin, Nat.cast_ofNat,
    hm] at h
  exact (h.div_const 2).congr fun k => by rw [doubled_sum]; ring

private theorem vanish (X Y : Matrix C C ℂ) (h : X * Y = 0) (k : ℕ) :
    X * (1 - (X + Y)) ^ k = X * (1 - X) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : X * (1 - (X + Y)) = (1 - X) * X := by
      rw [Matrix.mul_sub, Matrix.mul_add, h, add_zero, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_one]
    rw [pow_succ', ← Matrix.mul_assoc, step, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      show (1 - X) * X = X * (1 - X) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one], Matrix.mul_assoc, ← pow_succ']

private theorem split_sum (X Y : Matrix C C ℂ) (h : X * Y = 0) (k : Y * X = 0) (r : ℕ) :
    entropySum (X + Y) r = entropySum X r + entropySum Y r := by
  unfold entropySum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hY := vanish Y X k (i+1)
  rw [add_comm Y X] at hY
  rw [Matrix.add_mul, vanish X Y h, hY, Matrix.trace_add, Complex.add_re, add_div]

private theorem isometry_sum (U : Matrix C A ℂ) (hu : Uᴴ * U = 1) (ρ : DensityMatrix A) (r : ℕ) :
    entropySum ((1/2 : ℂ) • (U * ρ.matrix * Uᴴ)) r =
      entropySum ((1/2 : ℂ) • ρ.matrix) r := by
  rw [← Matrix.smul_mul, entropySum_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc, hu,
    Matrix.one_mul]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem supported (U : Matrix C A ℂ) (V : Matrix C B ℂ) (h : Uᴴ * V = 0)
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    ((1/2 : ℂ) • (U * X * Uᴴ)) * ((1/2 : ℂ) • (V * Y * Vᴴ)) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (U * X) Uᴴ, ← Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ, h, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
    smul_zero]

/-- Entropy of an equal mixture on orthogonal subspaces of arbitrary dimensions. -/
theorem orthogonal_half_entropy (ρ : DensityMatrix A) (σ : DensityMatrix B) (τ : DensityMatrix C)
    (U : Matrix C A ℂ) (V : Matrix C B ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (h : Uᴴ * V = 0) (heq : τ.matrix = (1/2 : ℂ) • (U * ρ.matrix * Uᴴ + V * σ.matrix * Vᴴ)) :
    τ.vonNeumann = Real.log 2 + (ρ.vonNeumann + σ.vonNeumann) / 2 := by
  have h' : Vᴴ * U = 0 := by
    simpa using congrArg Matrix.conjTranspose h
  have lim := (half_sum_limit ρ).add (half_sum_limit σ)
  have ht : Tendsto (entropySum τ.matrix) atTop
      (𝓝 ((ρ.vonNeumann + Real.log 2)/2 + (σ.vonNeumann + Real.log 2)/2)) :=
    lim.congr fun r => by
      rw [heq, smul_add, split_sum _ _ (supported U V h _ _) (supported V U h' _ _),
        isometry_sum U hu, isometry_sum V hv]
  rw [tendsto_nhds_unique (entropySum_tendsto τ) ht]
  ring

end Orthogonal

/-- Encode a register of dimension `n+1` into `n+1` uses of the symmetric helper. -/
def encode (n : ℕ) : KrausChannel (Fin (n+1)) (Out n) (Out n) where
  kraus e := (positiveTensorPower helper n).kraus e * encoder n
  complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, (positiveTensorPower helper n).complete, Matrix.one_mul,
      encoder_isometry]

theorem encode_symmetric (n : ℕ) : (encode n).complementary = encode n := by
  apply KrausChannel.ext
  funext x
  ext y i : 1
  change ((positiveTensorPower helper n).kraus y * encoder n) x i =
    ((positiveTensorPower helper n).kraus x * encoder n) y i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * encoder n j i)
    (congrArg (fun A => A.kraus x y j) (symmetric_power n))

theorem encode_map (n : ℕ) (X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    (encode n).map X = (1/2 : ℂ) • (excitation n * X * (excitation n)ᴴ +
      X.trace • Matrix.single (vacuum n) (vacuum n) 1) := by
  rw [← half_erasure]
  simp only [KrausChannel.map, encode, Matrix.conjTranspose_mul, Matrix.mul_assoc]

section Inclusions
variable (O : Type) [Fintype O] [DecidableEq O] (n : ℕ)

def delivered : Matrix (O × Out n) (O × Fin (n+1)) ℂ := (1 : Matrix O O ℂ) ⊗ₖ excitation n

def erased : Matrix (O × Out n) O ℂ :=
  Matrix.of fun p o => if (o, vacuum n) = p then 1 else 0

theorem delivered_isometry : (delivered O n)ᴴ * delivered O n = 1 := by
  rw [delivered, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, excitation_isometry, Matrix.one_kronecker_one]

theorem erased_isometry : (erased O n)ᴴ * erased O n = 1 := by
  ext i j : 1
  simp [erased, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite]

theorem orthogonal : (delivered O n)ᴴ * erased O n = 0 := by
  ext ⟨x,i⟩ y : 1
  simp [erased, delivered, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite,
    Matrix.kroneckerMap_apply, excitation_vacuum]

omit [Fintype O] in
theorem erased_entry (o x : O) (a : Out n) :
    erased O n (x,a) o = if a = vacuum n then if x = o then 1 else 0 else 0 := by
  by_cases ha : a = vacuum n <;> simp [erased, ha, eq_comm]

theorem erase_sandwich (X : Matrix O O ℂ) :
    erased O n * X * (erased O n)ᴴ = X ⊗ₖ Matrix.single (vacuum n) (vacuum n) (1 : ℂ) := by
  ext ⟨x,a⟩ ⟨y,b⟩ : 1
  by_cases ha : a = vacuum n <;> by_cases hb : b = vacuum n <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      erased_entry, ha, hb, Ne.symm, ite_mul, apply_ite]

end Inclusions

section Joint
variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem tensor_map_split (N : KrausChannel I O K) (n : ℕ)
    (X : Matrix (I × Fin (n+1)) (I × Fin (n+1)) ℂ) :
    (N.tensor (encode n)).map X = (1/2 : ℂ) •
      (delivered O n * (N.tensor (keep (Fin (n+1)))).map X * (delivered O n)ᴴ +
        erased O n * N.map (QIT.partialTraceB X) * (erased O n)ᴴ) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [show QIT.partialTraceB (0 : Matrix (I × Fin (n+1)) (I × Fin (n+1)) ℂ) = 0 from
      Matrix.ext fun i j => by simp [QIT.partialTraceB]]
    simp
  | h_add X Y hX hY =>
    simp only [QIT.partialTraceB_add, KrausChannel.map_add, hX, hY, Matrix.mul_add,
      Matrix.add_mul, smul_add]
    abel
  | h_std_basis i j c =>
    obtain ⟨x,a⟩ := i
    obtain ⟨y,b⟩ := j
    have htrace : QIT.partialTraceB (Matrix.single x y c ⊗ₖ Matrix.single a b (1 : ℂ)) =
        (Matrix.single a b (1 : ℂ)).trace • Matrix.single x y c :=
      QIT.partialTraceB_kronecker (Matrix.single x y c) (Matrix.single a b (1 : ℂ))
    rw [← mul_one c, ← Matrix.single_kronecker_single, KrausChannel.tensor_map,
      KrausChannel.tensor_map, encode_map, keep, KrausChannel.identity_map, htrace,
      KrausChannel.map_smul, erase_sandwich]
    simp only [delivered, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_smul,
      Matrix.kronecker_add, Matrix.smul_kronecker]

omit [DecidableEq K] in
/-- The encoded register can be entangled with the input to any other channel. -/
theorem output_entropy (N : KrausChannel I O K) (n : ℕ) (ρ : DensityMatrix (I × Fin (n+1))) :
    ((N.tensor (encode n)).output ρ).vonNeumann = Real.log 2 +
      (((N.tensor (keep (Fin (n+1)))).output ρ).vonNeumann +
        (N.output (discardRight ρ)).vonNeumann) / 2 :=
  orthogonal_half_entropy ((N.tensor (keep (Fin (n+1)))).output ρ)
    (N.output (discardRight ρ)) ((N.tensor (encode n)).output ρ)
    (delivered O n) (erased O n) (delivered_isometry O n) (erased_isometry O n)
    (orthogonal O n) (tensor_map_split N n ρ.matrix)

/-- The two half-erasure flags contribute equal entropy and cancel in coherent information. -/
theorem coherent_encode (N : KrausChannel I O K) (n : ℕ) (ρ : DensityMatrix (I × Fin (n+1))) :
    coherent (N.tensor (encode n)) ρ = (coherent N (discardRight ρ) +
      (((N.tensor (keep (Fin (n+1)))).output ρ).vonNeumann -
        ((N.complementary.tensor (keep (Fin (n+1)))).output ρ).vonNeumann)) / 2 := by
  have h : (N.tensor (encode n)).complementary =
      N.complementary.tensor (encode n).complementary := rfl
  rw [coherent, h, encode_symmetric, output_entropy, output_entropy, coherent]
  ring

end Joint

end CapacityPositivity.Erasure
end
end


