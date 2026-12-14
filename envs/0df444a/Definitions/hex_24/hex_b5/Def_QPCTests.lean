-- Prove2me | Definitions.hex_24.hex_b5.Def_QPCTests
-- name    : QPCTests
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:38:58.873761+00:00
-- url     : https://prove2.me/theorems/24b52c2c-2ee4-5ae5-88c0-006d7c799402
-- title:
--   Reductions and shifts of capacity thresholds
-- statement:
--   Tensoring with an additive auxiliary channel shifts both regularized rates and every finite block rate by the same rational number. Computing the cutoff on the resulting Choi table keeps the promise valid even when the cutoff reads individual entries.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Parallel, Positivity.Reduction, Positivity.Shift, Positivity.Consequences, Positivity.Additivity.

import Definitions.hex_ec.hex_a9.Def_QPCGames
import Definitions.hex_c4.hex_70.Def_QPCProblem
import Definitions.hex_95.hex_05.Def_QPCRates
import Definitions.hex_35.hex_5c.Def_QPCSearch

/- Positivity.Parallel -/
section
/-!
# Parallel channels in Choi coordinates

The input, receiver and environment use the same order of factors.
The last factor varies fastest. The description omits the environment.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity RegularizedHolevo Channels
open scoped Kronecker

/-- A parallel use of two independently specified channels. -/
def parallel (T R : Channel) : Channel where
  input := T.input * R.input
  output := T.output * R.output
  env := T.env * R.env
  input_pos := Nat.mul_pos T.input_pos R.input_pos
  output_pos := Nat.mul_pos T.output_pos R.output_pos
  kraus := ((T.kraus.tensor R.kraus).reindex finProdFinEquiv finProdFinEquiv).reindexKraus
    finProdFinEquiv

private theorem prod_single {d e : ℕ} (i j : Fin d × Fin e) :
    Matrix.single (finProdFinEquiv i) (finProdFinEquiv j) (1 : ℂ) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.single i j (1 : ℂ)) := by
  ext x y
  simp [Matrix.single_apply, Matrix.reindex_apply, ← Equiv.eq_symm_apply]

theorem parallel_choi (T R : Channel) (i j : Fin T.input × Fin R.input)
    (x y : Fin T.output × Fin R.output) :
    (parallel T R).choi (finProdFinEquiv i, finProdFinEquiv x)
      (finProdFinEquiv j, finProdFinEquiv y) =
      T.choi (i.1, x.1) (j.1, y.1) * R.choi (i.2, x.2) (j.2, y.2) := by
  change (((T.kraus.tensor R.kraus).reindex finProdFinEquiv finProdFinEquiv).reindexKraus
    finProdFinEquiv).map (Matrix.single (finProdFinEquiv i) (finProdFinEquiv j) 1)
      (finProdFinEquiv x) (finProdFinEquiv y) = _
  rw [KrausChannel.reindexKraus_map, prod_single, KrausChannel.reindex_map]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have h := T.kraus.tensor_map R.kraus (Matrix.single i.1 j.1 1) (Matrix.single i.2 j.2 1)
  rw [Matrix.single_kronecker_single, one_mul] at h
  exact congrArg (fun M => M x y) h

/-- The primitive-recursive tensor operation on descriptions implements the
physical product without making a choice of dilation from the code. -/
theorem encodes_parallel {T R : Channel} {s t : MatrixCode}
    (h : Encodes s T) (k : Encodes t R) : Encodes (s.tensor t) (parallel T R) := by
  let a (i x j y : ℕ) := (s.entry (i / t.1) (x / t.2.1) (j / t.1) (y / t.2.1)).times
    (t.entry (i % t.1) (x % t.2.1) (j % t.1) (y % t.2.1))
  refine ⟨fun i x j y => a i x j y, ?_, ?_⟩
  · change MatrixCode.pack (s.1 * t.1) (s.2.1 * t.2.1) a = _
    rw [h.dims.1, h.dims.2, k.dims.1, k.dims.2]
    exact MatrixCode.pack_eq _ _ _
  · intro i x j y
    obtain ⟨i, rfl⟩ := (@finProdFinEquiv T.input R.input).surjective i
    obtain ⟨j, rfl⟩ := (@finProdFinEquiv T.input R.input).surjective j
    obtain ⟨x, rfl⟩ := (@finProdFinEquiv T.output R.output).surjective x
    obtain ⟨y, rfl⟩ := (@finProdFinEquiv T.output R.output).surjective y
    rw [parallel_choi]
    have idx {d e : ℕ} (u : Fin d × Fin e) :
        (finProdFinEquiv u).val = u.2.val + e * u.1.val := rfl
    simp only [choi, Matrix.of_apply, h.entry, k.entry, a, k.dims.1, k.dims.2, idx,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ R.input_pos,
      Nat.add_mul_div_left _ _ R.output_pos, Nat.mod_eq_of_lt (Fin.isLt _),
      Nat.div_eq_of_lt (Fin.isLt _), zero_add, Fraction.rat_times, Rat.cast_mul]

theorem computable_parallel (t : MatrixCode) :
    Computable (fun s : MatrixCode => s.tensor t) :=
  MatrixCode.tensor_rec.to_comp.comp Computable.id (Computable.const t)

private def unpairChannel (T R : Channel) :
    Relabel (parallel T R).kraus (T.kraus.tensor R.kraus) where
  input := finProdFinEquiv.symm
  output := finProdFinEquiv.symm
  env := finProdFinEquiv.symm
  eq _ _ _ := rfl

private def interchange {I O K J B E X Y Z U V W : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    [Fintype J] [DecidableEq J] [Fintype B] [Fintype E]
    [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]
    [Fintype U] [DecidableEq U] [Fintype V] [Fintype W]
    (M : KrausChannel I O K) (N : KrausChannel J B E)
    (S : KrausChannel X Y Z) (T : KrausChannel U V W) :
    Relabel ((M.tensor N).tensor (S.tensor T)) ((M.tensor S).tensor (N.tensor T)) where
  input := Equiv.prodProdProdComm _ _ _ _
  output := Equiv.prodProdProdComm _ _ _ _
  env := Equiv.prodProdProdComm _ _ _ _
  eq k b i := mul_mul_mul_comm (M.kraus k.1.1 b.1.1 i.1.1) (N.kraus k.1.2 b.1.2 i.1.2)
    (S.kraus k.2.1 b.2.1 i.2.1) (T.kraus k.2.2 b.2.2 i.2.2)

/-- Group the two sets of n+1 factors, transporting all environment indices. -/
def regroupParallel (T R : Channel) : (n : ℕ) →
    Relabel (positiveTensorPower (parallel T R).kraus n)
      ((positiveTensorPower T.kraus n).tensor (positiveTensorPower R.kraus n))
  | 0 => unpairChannel T R
  | n+1 => ((regroupParallel T R n).tensor (unpairChannel T R)).trans
      (interchange (positiveTensorPower T.kraus n) (positiveTensorPower R.kraus n)
        T.kraus R.kraus)

local instance inputNe (T : Channel) : NeZero T.input := ⟨T.input_pos.ne'⟩
local instance outputNe (T : Channel) : NeZero T.output := ⟨T.output_pos.ne'⟩

theorem parallel_lower (T R : Channel) (n : ℕ) :
    T.q n + R.q n ≤ (parallel T R).q n ∧ T.p n + R.p n ≤ (parallel T R).p n := by
  unfold q p
  rw [(regroupParallel T R n).quantum_eq, (regroupParallel T R n).privateInfo_eq,
    ← add_div, ← add_div, ← add_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (quantum_tensor _ _) Scalar.log_two_pos.le) (by positivity),
    div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (private_tensor _ _) Scalar.log_two_pos.le) (by positivity)⟩

end CapacityPositivity
end
end

/- Positivity.Reduction -/
section
/-!
# From finite-block witnesses to simultaneous many-one reductions

These are implications. The construction of a channel from a game, and
recognition of the strict thresholds, are separate mathematical obligations.
-/

namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity RegularizedHolevo
open Nat.Partrec (Code)

variable {r : ℝ} {D : Promise}

/-- Exactly the two block conditions needed for the positivity reduction. -/
theorem joint_zero_iff :
    JointReduction 0 D ↔ ∃ g : Code → MatrixCode, Computable g ∧
      ∀ c, ∃ T, Encodes (g c) T ∧ D (g c) T ∧
        ((c.eval 0).Dom → ∃ n ρ, 0 < coherent (positiveTensorPower T.kraus n) ρ) ∧
        (¬(c.eval 0).Dom → ∀ n e, privateDifference (positiveTensorPower T.kraus n) e ≤ 0) := by
  simp only [JointReduction, simultaneous_positive_iff, simultaneous_zero_iff]

/-- One map works for both predicates, on all inputs of any c.e. source problem. -/
theorem joint_many_one (h : JointReduction r D) {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : REPred p) :
    ∃ g : α → MatrixCode, Computable g ∧ ∀ i, ∃ T, Encodes (g i) T ∧ D (g i) T ∧
      (p i ↔ r < T.Q) ∧ (p i ↔ r < T.P) := by
  obtain ⟨f, hf, hf'⟩ := (re_oneOne_halting_zero hp).to_many_one
  obtain ⟨s, hs, hred⟩ := h
  refine ⟨s ∘ f, hs.comp hf, fun i => ?_⟩
  obtain ⟨T, he, hd, hy, hn⟩ := hred (f i)
  refine ⟨T, he, hd, ?_⟩
  by_cases hi : p i
  · obtain ⟨hq, hqp⟩ := hy ((hf' i).mp hi)
    exact ⟨iff_of_true hi hq, iff_of_true hi (hq.trans_le hqp)⟩
  · obtain ⟨hp', hq⟩ := hn (mt (hf' i).mpr hi)
    exact ⟨iff_of_false hi (not_lt.mpr hq.le), iff_of_false hi (not_lt.mpr hp'.le)⟩

/-- Restricting even a partial decider to this range would decide halting. -/
private theorem no_decider {A : Channel → Prop} (g : Code → MatrixCode) (hg : Computable g)
    (red : ∀ c, ∃ T, Encodes (g c) T ∧ D (g c) T ∧ ((c.eval 0).Dom ↔ A T)) :
    ¬DecidableOn D A := by
  rintro ⟨f, hf, spec⟩
  choose T he hd hr using red
  choose b hb ha using fun c => spec (g c) (T c) (he c) (hd c)
  apply ComputablePred.halting_problem 0
  exact ComputablePred.computable_iff.mpr
    ⟨b, (hf.comp hg).of_eq_tot hb, funext fun c => propext ((hr c).trans (ha c).symm)⟩

theorem joint_undecidable (h : JointReduction r D) :
    ¬DecidableOn D (fun T => r < T.Q) ∧ ¬DecidableOn D (fun T => r < T.P) := by
  obtain ⟨g, hg, hred⟩ := joint_many_one h (ComputablePred.halting_problem_re 0)
  choose T he hd hq hp using hred
  exact ⟨no_decider g hg fun c => ⟨T c, he c, hd c, hq c⟩,
    no_decider g hg fun c => ⟨T c, he c, hd c, hp c⟩⟩

theorem joint_classification (h : JointReduction r D)
    (hq : RecognizableOn D (fun T => r < T.Q))
    (hp : RecognizableOn D (fun T => r < T.P)) : Classification r D := by
  refine ⟨⟨hq, ?_⟩, ⟨hp, ?_⟩, joint_undecidable h⟩
  · intro p hre
    obtain ⟨g, hg, hred⟩ := joint_many_one h hre
    choose T he hd hq' _ using hred
    exact ⟨g, hg, fun i => ⟨T i, he i, hd i, hq' i⟩⟩
  · intro p hre
    obtain ⟨g, hg, hred⟩ := joint_many_one h hre
    choose T he hd _ hp' using hred
    exact ⟨g, hg, fun i => ⟨T i, he i, hd i, hp' i⟩⟩

/-- A sound test catching every early positive private block yields the
zero plateau on the final code, including after the fixed replacement. -/
theorem delay_of_test (ℓ : MatrixCode → ℕ) (ε : ℝ)
    (g : Code → MatrixCode) (hg : Computable g)
    (test : Code → Prop) (htest : ComputablePred test)
    (sound : ∀ c, test c → (c.eval 0).Dom)
    (candidates : ∀ c, ∃ T, Encodes (g c) T ∧ T.P ≤ ε ∧
      ((c.eval 0).Dom → 0 < T.Q) ∧ (¬(c.eval 0).Dom → T.P = 0) ∧
      ∀ n, n + 1 ≤ ℓ (g c) → 0 < T.p n → test c) :
    JointReduction 0 (plateau ℓ 0 ε) := by
  obtain ⟨_, f, _, _, hf, spec⟩ := replace_accepted test htest sound
  refine ⟨g ∘ f, hg.comp hf, fun c => ?_⟩
  obtain ⟨T, he, hb, hy, hn, ht⟩ := candidates (f c)
  obtain ⟨miss, eq, _⟩ := spec c
  refine ⟨T, he, ⟨by simpa only [zero_add] using hb, ?_⟩,
    fun hc => ⟨hy (eq.mp hc), T.Q_le_P⟩, fun hc => ?_⟩
  · intro n hcut
    have hle : T.p n ≤ 0 := le_of_not_gt (mt (ht n hcut) miss)
    exact ⟨le_antisymm ((T.q_le_p n).trans hle) (T.q_nonneg n),
      le_antisymm hle ((T.q_nonneg n).trans (T.q_le_p n))⟩
  · have hp := hn (mt eq.mpr hc)
    exact ⟨hp, le_antisymm (T.Q_le_P.trans hp.le) ((T.q_nonneg 0).trans (T.q_le_Q 0))⟩

end CapacityPositivity
end

/- Positivity.Shift -/
section
/-!
# From a one-use additive factor to the prescribed threshold

This file isolates the use of one-shot additivity in Theorem 6. The rate
increment in the one-shot hypotheses is in nats. The cutoff for the base
channel is computed on the exact description of the eventual product.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity RegularizedHolevo Channels
open Filter Topology

/-- One use of R adds r bits to both optima for arbitrary partner channels. -/
def AddsRate (R : Channel) (r : ℝ) : Prop :=
  ∀ {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] [DecidableEq K]
    (N : KrausChannel I O K),
    quantumInfo (N.tensor R.kraus) = quantumInfo N + r * Real.log 2 ∧
    privateInfo (N.tensor R.kraus) = privateInfo N + r * Real.log 2

local instance shiftInputNe (T : Channel) : NeZero T.input := ⟨T.input_pos.ne'⟩
local instance shiftOutputNe (T : Channel) : NeZero T.output := ⟨T.output_pos.ne'⟩

variable {R : Channel} {r : ℝ}

private def associate {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    (N : KrausChannel I O K) (R : Channel) (n : ℕ) :
    Relabel ((N.tensor (positiveTensorPower R.kraus n)).tensor R.kraus)
      (N.tensor (positiveTensorPower R.kraus (n+1))) where
  input := Equiv.prodAssoc _ _ _
  output := Equiv.prodAssoc _ _ _
  env := Equiv.prodAssoc _ _ _
  eq k b i := mul_assoc (N.kraus k.1.1 b.1.1 i.1.1)
    ((positiveTensorPower R.kraus n).kraus k.1.2 b.1.2 i.1.2) (R.kraus.kraus k.2 b.2 i.2)

private theorem add_copies (h : AddsRate R r) {I O K : Type}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype O] [DecidableEq O] [Nonempty O]
    [Fintype K] [DecidableEq K] (N : KrausChannel I O K) (n : ℕ) :
    quantumInfo (N.tensor (positiveTensorPower R.kraus n)) =
      quantumInfo N + (↑(n+1 : ℕ) : ℝ) * (r * Real.log 2) ∧
    privateInfo (N.tensor (positiveTensorPower R.kraus n)) =
      privateInfo N + (↑(n+1 : ℕ) : ℝ) * (r * Real.log 2) := by
  induction n with
  | zero => simp only [zero_add, Nat.cast_one, one_mul]; exact h N
  | succ n ih =>
    have step := h (N.tensor (positiveTensorPower R.kraus n))
    rw [← (associate N R n).quantum_eq, ← (associate N R n).privateInfo_eq,
      step.1, step.2, ih.1, ih.2, Nat.cast_succ (n+1), add_mul, one_mul, add_assoc, add_assoc]
    exact ⟨rfl, rfl⟩

/-- The shift holds for each block separately, including entangled inputs. -/
theorem shift_blocks (h : AddsRate R r) (T : Channel) (n : ℕ) :
    (parallel T R).q n = T.q n + r ∧ (parallel T R).p n = T.p n + r := by
  have a := add_copies h (positiveTensorPower T.kraus n) n
  have normalize (z : ℝ) : (z + (↑(n+1 : ℕ) : ℝ) * (r * Real.log 2)) /
      Real.log 2 / (↑(n+1 : ℕ) : ℝ) = z / Real.log 2 / (↑(n+1 : ℕ) : ℝ) + r := by
    have hl := Scalar.log_two_pos
    field_simp
  unfold q p
  rw [(regroupParallel T R n).quantum_eq, (regroupParallel T R n).privateInfo_eq,
    a.1, a.2, normalize, normalize]
  exact ⟨rfl, rfl⟩

theorem shift_capacities (h : AddsRate R r) (T : Channel) :
    (parallel T R).Q = T.Q + r ∧ (parallel T R).P = T.P + r := by
  constructor
  · apply tendsto_nhds_unique (parallel T R).q_tendsto_Q
    exact (T.q_tendsto_Q.add_const r).congr (fun n => (shift_blocks h T n).1.symm)
  · apply tendsto_nhds_unique (parallel T R).p_tendsto_P
    exact (T.p_tendsto_P.add_const r).congr (fun n => (shift_blocks h T n).2.symm)

/-- The cutoff reads the actual product code, even when it inspects entries
or lengths irrelevant to the dimensions. -/
theorem shift_delay (delay : DelayStatement) (h : AddsRate R r) (hr : R.realRationalChoi)
    (ℓ : MatrixCode → ℕ) (hℓ : Cutoff ℓ) (ε : ℚ) (hε : 0 < ε) :
    JointReduction r (dichotomy ℓ r ε) := by
  obtain ⟨t, ht⟩ := (realRationalChoi_iff R).mp hr
  let f := fun s : MatrixCode => s.tensor t
  have hf : Computable f := computable_parallel t
  have hc : Cutoff (ℓ ∘ f) := ⟨hℓ.1.comp hf, fun s => hℓ.2 (f s)⟩
  obtain ⟨⟨g, hg, hg'⟩, _⟩ := delay _ hc ε hε
  refine ⟨f ∘ g, hf.comp hg, fun c => ?_⟩
  obtain ⟨T, he, ⟨hb, hp⟩, hy, hn⟩ := hg' c
  obtain ⟨hq, hP⟩ := shift_capacities h T
  have yes : (c.eval 0).Dom → r < (parallel T R).Q ∧ (parallel T R).Q ≤ (parallel T R).P := by
    intro hh
    exact ⟨hq.symm ▸ lt_add_of_pos_left r (hy hh).1, (parallel T R).Q_le_P⟩
  have no : ¬(c.eval 0).Dom → (parallel T R).P = r ∧ (parallel T R).Q = r := by
    intro hh
    rw [hq, hP, (hn hh).1, (hn hh).2, zero_add]
    exact ⟨rfl, rfl⟩
  refine ⟨parallel T R, encodes_parallel he ht, ⟨⟨?_, ?_⟩, ?_⟩, yes, no⟩
  · rw [hP, add_comm]
    exact add_le_add_right (by simpa only [zero_add] using hb) _
  · intro n hn'
    obtain ⟨hq', hp'⟩ := hp n hn'
    rw [(shift_blocks h T n).1, (shift_blocks h T n).2, hq', hp', zero_add]
    exact ⟨rfl, rfl⟩
  · by_cases hh : (c.eval 0).Dom
    · exact Or.inr (yes hh)
    · exact Or.inl (no hh).symm

end CapacityPositivity
end
end

/- Positivity.Consequences -/
section
/-!
# Logical dependencies of the three decision results

The recognizers below are unconditional. The equivalences isolate the
remaining reduction and the last implication isolates the use of an
additive factor. None of these implications supplies its own hypotheses.
-/

namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nat.Partrec (Code)

/-- The channel is specified entirely by its rational Choi matrix. -/
theorem strict_recognition (r : ℚ) (hr : 0 ≤ r) :
    ∃ yesQ yesP : MatrixCode → Prop, REPred yesQ ∧ REPred yesP ∧
      ∀ s T, Encodes s T → (yesQ s ↔ (r : ℝ) < T.Q) ∧ (yesP s ↔ (r : ℝ) < T.P) := by
  obtain ⟨q, hq, hq'⟩ := recognizable_quantum r hr
  obtain ⟨p, hp, hp'⟩ := recognizable_private r hr
  exact ⟨q, p, hq, hp, fun s T h => ⟨hq' s T h trivial, hp' s T h trivial⟩⟩

theorem classification_of_joint {r : ℚ} (hr : 0 ≤ r) {D : Promise}
    (h : JointReduction r D) : Classification r D := by
  obtain ⟨q, p, hq, hp, hf⟩ := strict_recognition r hr
  exact joint_classification h ⟨q, hq, fun s T he _ => (hf s T he).1⟩
    ⟨p, hp, fun s T he _ => (hf s T he).2⟩

theorem positivity_iff_joint : PositivityStatement ↔ JointReduction 0 unrestricted := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have eq : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
  rw [← eq] at h ⊢
  exact classification_of_joint le_rfl h

/-- A feasible bounded strategy need only imply halting. Constructing this
reduction does not require deciding exact equality of real game values. -/
theorem delay_of_bounded_games
    (build : ∀ ℓ, Cutoff ℓ → ∀ ε : ℚ, 0 < ε →
      ∃ (g : Code → MatrixCode) (G : Code → GameEncoding.Game),
        Computable g ∧ Computable G ∧
        (∀ c, GameEncoding.RealStrategy (G c) → (c.eval 0).Dom) ∧
        ∀ c, ∃ T, Encodes (g c) T ∧ T.P ≤ (ε : ℝ) ∧
          ((c.eval 0).Dom → 0 < T.Q) ∧ (¬(c.eval 0).Dom → T.P = 0) ∧
          ∀ n, n + 1 ≤ ℓ (g c) → 0 < T.p n → GameEncoding.RealStrategy (G c)) :
    DelayStatement := by
  intro ℓ hℓ ε hε
  obtain ⟨g, G, hg, hG, hs, hc⟩ := build ℓ hℓ ε hε
  obtain ⟨test, ht, hsound, hall⟩ := GameEncoding.real_game_test G hG hs
  suffices h : JointReduction 0 (plateau ℓ 0 ε) from ⟨h, joint_undecidable h⟩
  apply delay_of_test ℓ ε g hg test ht hsound
  intro c
  obtain ⟨T, he, hp, hy, hn, hd⟩ := hc c
  exact ⟨T, he, hp, hy, hn, fun n hcut hpos => hall c (hd n hcut hpos)⟩

theorem forget_promise {r : ℝ} {D : Promise} (h : JointReduction r D) :
    JointReduction r unrestricted := by
  obtain ⟨g, hg, hred⟩ := h
  refine ⟨g, hg, fun c => ?_⟩
  obtain ⟨T, he, _, hT⟩ := hred c
  exact ⟨T, he, trivial, hT⟩

theorem positivity_of_delay (d : DelayStatement) : PositivityStatement :=
  positivity_iff_joint.mpr (forget_promise
    (d _ ⟨Computable.const 1, fun _ => zero_lt_one⟩ 1 zero_lt_one).1)

/-- The additivity hypothesis refers only to a single appended use.
The cutoff is applied after the full product code has been computed. -/
theorem thresholds_of_delay (d : DelayStatement)
    (factor : ∀ r : ℚ, 0 ≤ r → ∃ R : Channel, R.realRationalChoi ∧ AddsRate R r) :
    ThresholdStatement := by
  intro r hr
  obtain ⟨R, hR, ha⟩ := factor r hr
  have red := shift_delay d ha hR
  constructor
  · exact classification_of_joint hr (forget_promise
      (red _ ⟨Computable.const 1, fun _ => zero_lt_one⟩ 1 zero_lt_one))
  · intro ℓ hℓ ε hε
    exact (joint_undecidable (red ℓ hℓ ε hε)).1

end CapacityPositivity
end

/- Positivity.Additivity -/
section
/-!
# The threshold shift without an additivity assumption

The two branches of the auxiliary channel have direct information
bounds. Combining them with the public flag proves the special case
of Hadamard additivity needed for Theorem 6.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity Channels

theorem rateChannel_adds {d : ℕ} (hd : 0 < d) (p : ℚ)
    (hp : (p : ℝ) ∈ Set.Icc (0:ℝ) 1) :
    AddsRate (rateChannel hd p hp) ((p : ℝ) * Real.log d / Real.log 2) := by
  intro I O K _ _ _ _ _ _ _ _ N
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (rateChannel hd p hp).input := ⟨(rateChannel hd p hp).input_pos.ne'⟩
  let _ : NeZero (rateChannel hd p hp).output := ⟨(rateChannel hd p hp).output_pos.ne'⟩
  let u : Fin d := ⟨0,hd⟩
  let e : Relabel (rateChannel hd p hp).kraus (auxiliary u p hp) :=
    ⟨Equiv.refl (Fin d), (Fintype.equivFin (Bool × Fin d)).symm,
      (Fintype.equivFin (Bool × Fin d)).symm, fun _ _ _ => rfl⟩
  let i : Relabel N N := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩
  have h := auxiliary_optima u p hp
  rw [(i.tensor e).quantum_eq, (i.tensor e).privateInfo_eq, quantum_additive_aux,
    private_additive_aux N u _ _ (coherent_send_lower N u), h.1, h.2, Fintype.card_fin,
    div_mul_cancel₀ _ Scalar.log_two_pos.ne']
  exact ⟨rfl, rfl⟩

/-- A single rational channel works for every finite partner. -/
theorem additive_factors (r : ℚ) (hr : 0 ≤ r) :
    ∃ R : Channel, R.realRationalChoi ∧
      ∀ {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
        [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] [DecidableEq K]
        (N : KrausChannel I O K),
        quantumInfo (N.tensor R.kraus) = quantumInfo N + (r : ℝ) * Real.log 2 ∧
        privateInfo (N.tensor R.kraus) = privateInfo N + (r : ℝ) * Real.log 2 := by
  let a := max 1 ⌈r⌉₊
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq : (0:ℚ) < a := by exact_mod_cast ha
  have hle : r ≤ (a : ℚ) := (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_right _ _))
  let b := r / (a : ℚ)
  have hb : (b : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact_mod_cast (div_nonneg hr hq.le)
    · exact_mod_cast ((div_le_one hq).mpr hle)
  have hd : 0 < 2 ^ a := pow_pos (by decide) _
  have rate : (b : ℝ) * Real.log (↑(2 ^ a : ℕ) : ℝ) / Real.log 2 = (r : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hl := Scalar.log_two_pos
    simp only [b, Rat.cast_div, Rat.cast_natCast]
    field_simp
  have add : AddsRate (rateChannel hd b hb) ((b : ℝ) * Real.log (↑(2 ^ a : ℕ) : ℝ) / Real.log 2) :=
    rateChannel_adds hd b hb
  rw [rate] at add
  exact ⟨_, rateChannel_rational hd b hb, add⟩

/-- Computability acts on the rational descriptions. All block rates and
both regularized capacities shift by the same number of bits. -/
theorem exact_shift (r : ℚ) (hr : 0 ≤ r) :
    ∃ g : MatrixCode → MatrixCode, Computable g ∧
      ∀ s T, Encodes s T → ∃ U, Encodes (g s) U ∧
        U.Q = T.Q + r ∧ U.P = T.P + r ∧
        ∀ n, U.q n = T.q n + r ∧ U.p n = T.p n + r := by
  obtain ⟨R, hR, h⟩ := additive_factors r hr
  obtain ⟨t, ht⟩ := (realRationalChoi_iff R).mp hR
  refine ⟨_, computable_parallel t, fun s T he => ?_⟩
  obtain ⟨hq, hp⟩ := shift_capacities (R := R) (r := r) h T
  exact ⟨_, encodes_parallel he ht, hq, hp, shift_blocks (R := R) (r := r) h T⟩

theorem threshold_of_delay (d : DelayStatement) : ThresholdStatement :=
  thresholds_of_delay d additive_factors

end CapacityPositivity
end
end


