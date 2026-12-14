-- Prove2me | Definitions.hex_42.hex_9c.Def_QPCMemory
-- name    : QPCMemory
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:39:51.023659+00:00
-- url     : https://prove2.me/theorems/429cfeb6-2fa2-5b36-a519-69a568b0b4f6
-- title:
--   Finite memory witnesses for a channel comparison
-- statement:
--   Two channels with classical input are compared by the Holevo information of a joint ensemble with a memory register. Telescoping a product, purifying the input and averaging unitary encodings bound the memory needed to witness a violation at a specified blocklength.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Pair, Positivity.Telescoping, Positivity.Padded, Positivity.Binary, Positivity.Balanced.

import Definitions.hex_41.hex_91.Def_QPCCoding
import Definitions.hex_95.hex_05.Def_QPCRates
import Definitions.hex_24.hex_b5.Def_QPCTests
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FinCases

/- Positivity.Pair -/
section
/-!
# The channel comparison at finite memory dimension

Both channels have the same input and receiver size. Their environment
dimensions can differ. The order is expressed on arbitrary joint inputs.
For channels that ignore off-diagonal input entries this is equivalent
to using a classical input register.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity Channels

structure Pair where
  input : ℕ
  output : ℕ
  leftEnv : ℕ
  rightEnv : ℕ
  input_pos : 0 < input
  output_pos : 0 < output
  left : KrausChannel (Fin input) (Fin output) (Fin leftEnv)
  right : KrausChannel (Fin input) (Fin output) (Fin rightEnv)

namespace Pair

variable (p : Pair)

def first : Channel :=
  ⟨p.input, p.output, p.leftEnv, p.input_pos, p.output_pos, p.left⟩

def second : Channel :=
  ⟨p.input, p.output, p.rightEnv, p.input_pos, p.output_pos, p.right⟩

def ClassicalInput : Prop :=
  ∀ i j : Fin p.input, i ≠ j →
    p.left.map (Matrix.single i j 1) = 0 ∧ p.right.map (Matrix.single i j 1) = 0

def advantage {L : Type} [Fintype L] [DecidableEq L] (s : Signals (Fin p.input × L)) : ℝ :=
  (imageEnsemble (p.left.tensor KrausChannel.identity) s).information -
  (imageEnsemble (p.right.tensor KrausChannel.identity) s).information

def Witness (b : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L), Fintype.card L ≤ b ∧
    ∃ s : Signals (Fin p.input × L), 0 < p.advantage s

def Violated : Prop := ∃ b, p.Witness b

def bound (n : ℕ) : ℕ :=
  2 * (2 * (2 * (p.input * p.output * 4))) ^ (2 * (n+1))

end Pair
end CapacityPositivity
end
end

/- Positivity.Telescoping -/
section
/-!
# Telescoping the conditional information comparison

Appending the untouched memory to each output cancels the common
classical-label versus memory term. The difference can therefore be computed
from the Holevo informations of two ordinary output ensembles.

For a pair of channels, the left test carries the right environment and
the right test carries the left receiver. Both tests allow correlations
with the original memory and preserve the original probability law.
-/

noncomputable section
namespace CapacityPositivity.Telescoping

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
open scoped Matrix Kronecker

variable {I O K J B E L : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L]

def keep (L : Type) [Fintype L] [DecidableEq L] : KrausChannel L L Unit := KrausChannel.identity

def info (N : KrausChannel I O K) (e : Signals I) : ℝ :=
  (imageEnsemble N e).information

/-- Receiver minus environment Holevo information, with the same memory on both sides. -/
def difference (N : KrausChannel I O K) (e : Signals (I × L)) : ℝ :=
  info (N.tensor (keep L)) e - info (N.complementary.tensor (keep L)) e

def Nonpositive (N : KrausChannel I O K) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (e : Signals (I × L)), difference N e ≤ 0

def Through (N : KrausChannel I O K) (b : ℕ) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L ≤ b →
    ∀ e : Signals (I × L), difference N e ≤ 0

def Witness (N : KrausChannel I O K) (b : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L), Fintype.card L ≤ b ∧
    ∃ e : Signals (I × L), 0 < difference N e

def move (u : I ≃ J) (s : Signals I) : Signals J where
  size := s.size
  weight := s.weight
  weight_nonneg := s.weight_nonneg
  weight_sum := s.weight_sum
  state i := (s.state i).reindex u
  state_mem _ := Set.mem_univ _

def post (N : KrausChannel I O K) (s : Signals I) : Signals O where
  size := s.size
  weight := s.weight
  weight_nonneg := s.weight_nonneg
  weight_sum := s.weight_sum
  state i := N.output (s.state i)
  state_mem _ := Set.mem_univ _

omit [DecidableEq K] in
private theorem info_eq (N : KrausChannel I O K) (s : Signals I) :
    info N s = (N.output s.average).vonNeumann -
      ∑ i, s.weight i * (N.output (s.state i)).vonNeumann := by
  rw [info, Ensemble.information, average_image]
  rfl

omit [DecidableEq K] [DecidableEq E] in
theorem info_relabel {N : KrausChannel I O K} {M : KrausChannel J B E}
    (r : Relabel N M) (s : Signals I) : info N s = info M (move r.input s) := by
  have ha : (move r.input s).average = s.average.reindex r.input := s.reindex_average _
  rw [info_eq, info_eq, ha, r.entropy]
  exact congrArg ((N.output s.average).vonNeumann - ·)
    (Finset.sum_congr rfl fun i _ => congrArg (s.weight i * ·) (r.entropy _).symm)

omit [DecidableEq K] [DecidableEq E] in
theorem info_comp (N : KrausChannel I O K) (M : KrausChannel O B E) (s : Signals I) :
    info (M.comp N) s = info M (post N s) := by
  have ha : (post N s).average = N.output s.average := average_image N s
  have h (ρ : DensityMatrix I) : (M.comp N).output ρ = M.output (N.output ρ) :=
    DensityMatrix.ext (M.comp_map N ρ.matrix)
  rw [info_eq, info_eq, ha, h]
  exact congrArg ((M.output (N.output s.average)).vonNeumann - ·)
    (Finset.sum_congr rfl fun i _ =>
      congrArg (s.weight i * ·) (congrArg DensityMatrix.vonNeumann (h _)))

/-- Apply the right channel first, leaving the left input untouched. -/
private def staged (N : KrausChannel I O K) (M : KrausChannel J B E) :
    Relabel (N.tensor M) ((N.tensor (keep B)).comp ((keep I).tensor M)) where
  input := Equiv.refl _
  output := Equiv.refl _
  env := {
    toFun := fun p => (((), p.2), (p.1, ()))
    invFun := fun p => (p.2.1, p.1.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  eq k b i := by
    change (N.kraus k.1 ⊗ₖ M.kraus k.2) b i =
      ((N.kraus k.1 ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ M.kraus k.2)) b i
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq K] [DecidableEq E] in
theorem info_tensor (N : KrausChannel I O K) (M : KrausChannel J B E) (s : Signals (I × J)) :
    info (N.tensor M) s = info (N.tensor (keep B)) (post ((keep I).tensor M) s) := by
  have he : move (staged N M).input s = s := by
    have hx : ∀ ρ : DensityMatrix (I × J), ρ.reindex (Equiv.refl _) = ρ :=
      fun _ => DensityMatrix.ext rfl
    cases s
    simp [staged, move, hx]
  rw [info_relabel (staged N M), he, info_comp]

private def reassociate (N : KrausChannel I O K) (M : KrausChannel J B E) (L : Type)
    [Fintype L] [DecidableEq L] :
    Relabel ((N.tensor M).tensor (keep L)) (N.tensor (M.tensor (keep L))) where
  input := Equiv.prodAssoc _ _ _
  output := Equiv.prodAssoc _ _ _
  env := Equiv.prodAssoc _ _ _
  eq k b i := mul_assoc (N.kraus k.1.1 b.1.1 i.1.1) (M.kraus k.1.2 b.1.2 i.1.2)
    ((keep L).kraus k.2 b.2 i.2)

def reverseAssoc (I J L : Type) : (I × J) × L ≃ J × (I × L) :=
  ((Equiv.prodComm I J).prodCongr (Equiv.refl L)).trans (Equiv.prodAssoc J I L)

private def reverseStages (N : KrausChannel I O K) (M : KrausChannel J B E) (L : Type)
    [Fintype L] [DecidableEq L] :
    Relabel ((N.tensor M).tensor (keep L)) (M.tensor (N.tensor (keep L))) where
  input := reverseAssoc _ _ _
  output := reverseAssoc _ _ _
  env := reverseAssoc _ _ _
  eq k b i := by
    change N.kraus k.1.1 b.1.1 i.1.1 * M.kraus k.1.2 b.1.2 i.1.2 *
      (keep L).kraus k.2 b.2 i.2 =
      M.kraus k.1.2 b.1.2 i.1.2 * (N.kraus k.1.1 b.1.1 i.1.1 * (keep L).kraus k.2 b.2 i.2)
    rw [mul_comm (N.kraus _ _ _) (M.kraus _ _ _), mul_assoc]

def leftTest (M : KrausChannel J B E) (s : Signals ((I × J) × L)) : Signals (I × (E × L)) :=
  post ((keep I).tensor (M.complementary.tensor (keep L))) (move (Equiv.prodAssoc _ _ _) s)

def rightTest (N : KrausChannel I O K) (s : Signals ((I × J) × L)) : Signals (J × (O × L)) :=
  post ((keep J).tensor (N.tensor (keep L))) (move (reverseAssoc _ _ _) s)

/-- The common middle information is that of the left receiver, the right
environment, and the original memory. The input ensemble may be entangled. -/
theorem tensor_difference (N : KrausChannel I O K) (M : KrausChannel J B E)
    (s : Signals ((I × J) × L)) :
    difference (N.tensor M) s = difference N (leftTest M s) + difference M (rightTest N s) := by
  let mid := info ((N.tensor M.complementary).tensor (keep L)) s
  have hl : difference N (leftTest M s) =
      mid - info (((N.tensor M).complementary).tensor (keep L)) s := by
    change _ = info ((N.tensor M.complementary).tensor (keep L)) s -
      info ((N.complementary.tensor M.complementary).tensor (keep L)) s
    rw [info_relabel (reassociate N M.complementary L),
      info_relabel (reassociate N.complementary M.complementary L),
      info_tensor N, info_tensor N.complementary]
    rfl
  have hr : difference M (rightTest N s) =
      info ((N.tensor M).tensor (keep L)) s - mid := by
    unfold mid
    rw [info_relabel (reverseStages N M L), info_relabel (reverseStages N M.complementary L),
      info_tensor M, info_tensor M.complementary]
    rfl
  rw [hl, hr, difference]
  ring

/-- An explicit memory bound and the exact number of labels in the test ensemble. -/
def WitnessAt (N : KrausChannel I O K) (b m : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L), Fintype.card L ≤ b ∧
    ∃ e : Signals (I × L), e.size = m ∧ 0 < difference N e

variable {N : KrausChannel I O K} {M : KrausChannel J B E} {b c d m : ℕ}

theorem nonpositive_symmetric {A : KrausChannel I O O} (h : A.complementary = A) :
    Nonpositive A := by
  intro L _ _ e
  rw [difference, h, sub_self]

theorem Nonpositive.tensor (h : Nonpositive N) (k : Nonpositive M) :
    Nonpositive (N.tensor M) := by
  intro L _ _ s
  rw [tensor_difference]
  exact add_nonpos (h _ _) (k _ _)

theorem Nonpositive.power (h : Nonpositive N) (n : ℕ) :
    Nonpositive (positiveTensorPower N n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tensor h

theorem Nonpositive.through (h : Nonpositive N) (b : ℕ) : Through N b :=
  fun L _ _ _ e => h L e

theorem Through.no_witness (h : Through N b) : ¬Witness N b := by
  rintro ⟨L, _, _, hL, s, hs⟩
  exact hs.not_ge (h L hL s)

theorem through_iff (N : KrausChannel I O K) (b : ℕ) : Through N b ↔ ¬Witness N b := by
  refine ⟨Through.no_witness, fun h L _ _ hL s => le_of_not_gt fun hs => ?_⟩
  exact h ⟨L, inferInstance, inferInstance, hL, s, hs⟩

theorem WitnessAt.weaken (h : WitnessAt N b m) (le : b ≤ c) : WitnessAt N c m := by
  obtain ⟨L, f, e, hL, s⟩ := h
  exact ⟨L, f, e, hL.trans le, s⟩

theorem WitnessAt.forget (h : WitnessAt N b m) : Witness N b := by
  obtain ⟨L, f, e, hL, s, _, hs⟩ := h
  exact ⟨L, f, e, hL, s, hs⟩

/-- A positive test on a product has a positive summand. This step keeps
the label law unchanged and appends exactly one output to the memory. -/
theorem WitnessAt.split (h : WitnessAt (N.tensor M) b m) :
    WitnessAt N (Fintype.card E * b) m ∨ WitnessAt M (Fintype.card O * b) m := by
  obtain ⟨L, _, _, hL, s, hsize, hs⟩ := h
  rw [tensor_difference] at hs
  by_cases hl : 0 < difference N (leftTest M s)
  · left
    exact ⟨E × L, inferInstance, inferInstance, by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_left _ hL, leftTest M s, hsize, hl⟩
  · right
    exact ⟨O × L, inferInstance, inferInstance, by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul_left _ hL, rightTest N s, hsize, by linarith⟩

/-- A test on `n+1` factors reduces to one on a single factor with at most
`d^n` times the original memory dimension. -/
theorem WitnessAt.power {n : ℕ} (h : WitnessAt (positiveTensorPower N n) b m)
    (ho : Fintype.card O ≤ d) (hk : Fintype.card K ≤ d) :
    WitnessAt N (d ^ n * b) m := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero, one_mul]
    exact h
  | succ n ih =>
    change WitnessAt ((positiveTensorPower N n).tensor N) b m at h
    rcases h.split with h₁ | h₂
    · refine (ih h₁).weaken ?_
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    · refine h₂.weaken ?_
      rw [positiveTensorIndex_card]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ho _)

theorem Through.tensor (h : Through N (Fintype.card E * b))
    (k : Through M (Fintype.card O * b)) : Through (N.tensor M) b := by
  intro L _ _ hL s
  rw [tensor_difference]
  exact add_nonpos (h (E × L) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_left _ hL) _)
    (k (O × L) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul_left _ hL) _)

theorem Through.power {n : ℕ} (h : Through N (d ^ n * b))
    (ho : Fintype.card O ≤ d) (hk : Fintype.card K ≤ d) :
    Through (positiveTensorPower N n) b := by
  intro L _ _ hL s
  by_contra! hs
  have w : WitnessAt (positiveTensorPower N n) b s.size :=
    ⟨L, inferInstance, inferInstance, hL, s, rfl, hs⟩
  exact h.no_witness (w.power ho hk).forget

private def adjoinUnit (N : KrausChannel I O K) :
    Relabel N (N.tensor (keep Unit)) where
  input := (Equiv.prodUnique I Unit).symm
  output := (Equiv.prodUnique O Unit).symm
  env := (Equiv.prodUnique K Unit).symm
  eq k o i := by
    change N.kraus k o i = N.kraus k o i * (1 : Matrix Unit Unit ℂ) () ()
    simp

theorem private_eq (N : KrausChannel I O K) (s : Signals I) :
    privateDifference N s = difference N (move (Equiv.prodUnique I Unit).symm s) :=
  congrArg₂ (· - ·) (info_relabel (adjoinUnit N) s) (info_relabel (adjoinUnit N.complementary) s)

theorem private_witness {s : Signals I} (h : 0 < privateDifference N s) :
    WitnessAt N 1 s.size := by
  rw [private_eq] at h
  exact ⟨Unit, inferInstance, inferInstance, by simp, _, rfl, h⟩

theorem Nonpositive.private_le (h : Nonpositive N) (s : Signals I) : privateDifference N s ≤ 0 := by
  rw [private_eq]
  exact h _ _

theorem capacities_zero (T : Channel) (h : Nonpositive T.kraus) : T.P = 0 ∧ T.Q = 0 :=
  (simultaneous_zero_iff T).mpr fun n s => (h.power n).private_le s

theorem parallel_zero (T R : Channel) (h : Nonpositive T.kraus) (k : Nonpositive R.kraus) :
    (parallel T R).P = 0 ∧ (parallel T R).Q = 0 := by
  apply (simultaneous_zero_iff _).mpr
  intro n s
  rw [← (regroupParallel T R n).private_eq s]
  exact ((h.power n).tensor (k.power n)).private_le _

/-- A positive private difference on a block of a parallel channel has a
positive one-factor test with the same alphabet. Only the receiver and
environment dimensions enter the memory count. -/
theorem parallel_witness_at (T R : Channel) (n d : ℕ)
    (ht : T.output ≤ d) (kt : T.env ≤ d) (hr : R.output ≤ d) (kr : R.env ≤ d)
    (s : Signals (PositiveTensorIndex (Fin (parallel T R).input) n))
    (hp : 0 < privateDifference (positiveTensorPower (parallel T R).kraus n) s) :
    WitnessAt T.kraus (d ^ (2 * n + 1)) s.size ∨
      WitnessAt R.kraus (d ^ (2 * n + 1)) s.size := by
  rw [← (regroupParallel T R n).private_eq s] at hp
  have bound (k : ℕ) (hk : k ≤ d) :
      d ^ n * (Fintype.card (PositiveTensorIndex (Fin k) n) * 1) ≤ d ^ (2 * n + 1) := by
    rw [positiveTensorIndex_card, Fintype.card_fin, mul_one,
      show 2 * n + 1 = n + (n+1) by omega, pow_add d n (n+1)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
  rcases (private_witness hp).split with h | h
  · left
    exact (h.power (d := d) (by simpa using ht) (by simpa using kt)).weaken (bound _ kr)
  · right
    exact (h.power (d := d) (by simpa using hr) (by simpa using kr)).weaken (bound _ ht)

theorem parallel_witness (T R : Channel) (n d : ℕ)
    (ht : T.output ≤ d) (kt : T.env ≤ d) (hr : R.output ≤ d) (kr : R.env ≤ d)
    (hp : 0 < (parallel T R).p n) :
    Witness T.kraus (d ^ (2 * n + 1)) ∨ Witness R.kraus (d ^ (2 * n + 1)) := by
  rw [lt_p_iff] at hp
  simp only [zero_mul] at hp
  obtain ⟨s, hs⟩ := hp
  exact (parallel_witness_at T R n d ht kt hr kr s hs).imp WitnessAt.forget WitnessAt.forget

/-- For a symmetric helper the only possible positive summand is a use
of the first channel. The spectator dimension is at most `d^(2(n+1)-1)`. -/
theorem parallel_witness_left (T R : Channel) (n d : ℕ)
    (ht : T.output ≤ d) (kt : T.env ≤ d) (hr : R.output ≤ d) (kr : R.env ≤ d)
    (hR : Nonpositive R.kraus) (hp : 0 < (parallel T R).p n) :
    Witness T.kraus (d ^ (2 * n + 1)) :=
  (parallel_witness T R n d ht kt hr kr hp).resolve_right (hR.through _).no_witness

end CapacityPositivity.Telescoping
end
end

/- Positivity.Padded -/
section
/-!
# Padding a rational dilation at the receiver

Use the rational Gram rows as Kraus operators and embed the original
output into the first coordinates of a space as large as the new
environment. Tensoring this embedding with the identity on any memory
preserves output entropy, including for entangled inputs.
-/

noncomputable section
namespace CapacityPositivity.Padded

open Noncomputability Noncomputability.Channel
open Nonadditivity Channels Entropy StateEnsembles RegularizedHolevo
open Telescoping
open scoped Matrix Kronecker

section Isometry

variable {I O K B E L : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
  [Fintype B] [Fintype E] [Fintype L] [DecidableEq L]

private def extend [DecidableEq O] (T : KrausChannel I O K) (V : Matrix B O ℂ)
    (hv : Vᴴ * V = 1) : KrausChannel I B K where
  kraus k := V * T.kraus k
  complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hv,
      Matrix.one_mul, T.complete]

private theorem extend_map [DecidableEq O] (T : KrausChannel I O K) (V : Matrix B O ℂ)
    (hv : Vᴴ * V = 1) (X : Matrix I I ℂ) :
    (extend T V hv).map X = V * T.map X * Vᴴ := by
  simp only [KrausChannel.map, extend, Matrix.conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

private theorem tensor_map (N : KrausChannel I O K) (P : KrausChannel I B E)
    (V : Matrix B O ℂ) (h : ∀ X, P.map X = V * N.map X * Vᴴ)
    (X : Matrix (I × L) (I × L) ℂ) :
    let U := V ⊗ₖ (1 : Matrix L L ℂ)
    (P.tensor (keep L)).map X = U * (N.tensor (keep L)).map X * Uᴴ := by
  dsimp only
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => rw [KrausChannel.map_add, KrausChannel.map_add, hx, hy,
      Matrix.mul_add, Matrix.add_mul]
  | h_std_basis i j z =>
    obtain ⟨i,l⟩ := i
    obtain ⟨j,u⟩ := j
    rw [← mul_one z, ← Matrix.single_kronecker_single, KrausChannel.tensor_map,
      KrausChannel.tensor_map, h, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem output_entropy [DecidableEq O] [DecidableEq B]
    (N : KrausChannel I O K) (P : KrausChannel I B E)
    (V : Matrix B O ℂ) (hv : Vᴴ * V = 1) (h : ∀ X, P.map X = V * N.map X * Vᴴ)
    (ρ : DensityMatrix (I × L)) :
    ((P.tensor (keep L)).output ρ).vonNeumann = ((N.tensor (keep L)).output ρ).vonNeumann := by
  let U := V ⊗ₖ (1 : Matrix L L ℂ)
  have hu : Uᴴ * U = 1 := by
    rw [show U = V ⊗ₖ (1 : Matrix L L ℂ) from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hv, Matrix.one_mul, Matrix.one_kronecker_one]
  apply DensityMatrix.entropy_eq_of_padded_charpoly _ _ (Fintype.card (O × L)) (Fintype.card (B × L))
  rw [KrausChannel.output_matrix, KrausChannel.output_matrix, tensor_map N P V h]
  have hc := Matrix.charpoly_mul_comm' (U * (N.tensor (keep L)).map ρ.matrix) Uᴴ
  rw [← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul] at hc
  exact hc

private theorem info_formula [DecidableEq O] (N : KrausChannel I O K) (s : Signals I) :
    info N s = (N.output s.average).vonNeumann -
      ∑ i, s.weight i * (N.output (s.state i)).vonNeumann := by
  rw [info, Ensemble.information, average_image]
  rfl

end Isometry

variable (N : Channel) (w : GramCode) (hw : w.1 = N.input * N.output * 4)
    (h : ∀ i j, N.choi i j = ∑ k, (GramCode.factor N w k i : ℂ) * (GramCode.factor N w k j : ℂ))

include hw in
theorem output_le : N.output ≤ w.1 := by
  have ht : 1 * N.output ≤ N.input * N.output := Nat.mul_le_mul_right _ N.input_pos
  rw [one_mul] at ht
  omega

private def inclusion (hw : w.1 = N.input * N.output * 4) : Matrix (Fin w.1) (Fin N.output) ℂ :=
  (1 : Matrix (Fin w.1) (Fin w.1) ℂ).submatrix id (Fin.castLEEmb (output_le N w hw))

private theorem inclusion_iso : (inclusion N w hw)ᴴ * inclusion N w hw = 1 := by
  rw [inclusion, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one_embedding]

private def gram : KrausChannel (Fin N.input) (Fin N.output) (Fin w.1) :=
  (N.ofGram w.1 (GramCode.factor N w) h).kraus

/-- The output and environment both use the Gram table's row dimension. -/
def channel : KrausChannel (Fin N.input) (Fin w.1) (Fin w.1) :=
  extend (gram N w h) (inclusion N w hw) (inclusion_iso N w hw)

theorem entry (k x : Fin w.1) (i : Fin N.input) :
    (channel N w hw h).kraus k x i =
      if x.val < N.output then ((GramCode.value w k.val i.val x.val).rat : ℂ) else 0 := by
  change (inclusion N w hw * (gram N w h).kraus k) x i = _
  rw [Matrix.mul_apply]
  simp only [inclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.ext_iff,
    Fin.coe_castLEEmb, Fin.val_castLE]
  split
  next hx =>
    rw [Finset.sum_eq_single_of_mem (⟨x.val, hx⟩ : Fin N.output) (Finset.mem_univ _)]
    · rw [if_pos rfl, one_mul]
      rfl
    · intro y _ hy
      rw [if_neg (fun he => hy (Fin.ext he.symm)), zero_mul]
  next hx =>
    exact Finset.sum_eq_zero fun y _ => by
      rw [if_neg (ne_of_gt (lt_of_lt_of_le y.isLt (not_lt.mp hx))), zero_mul]

private theorem map_eq (X : Matrix (Fin N.input) (Fin N.input) ℂ) :
    (channel N w hw h).map X = inclusion N w hw * N.kraus.map X * (inclusion N w hw)ᴴ := by
  have hm : (gram N w h).map X = N.kraus.map X := by
    apply Channel.map_eq_of_units
    intro i j
    ext x y : 1
    exact congrArg (fun A => A (i,x) (j,y)) (N.ofGram_choi w.1 (GramCode.factor N w) h)
  rw [channel, extend_map, hm]

theorem kill (i j : Fin N.input) (hz : N.kraus.map (Matrix.single i j 1) = 0) :
    (channel N w hw h).map (Matrix.single i j 1) = 0 := by
  rw [map_eq, hz, Matrix.mul_zero, Matrix.zero_mul]

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Padding preserves the Holevo information for an arbitrary memory. -/
theorem info_eq (s : Signals (Fin N.input × L)) :
    info ((channel N w hw h).tensor (keep L)) s = info (N.kraus.tensor (keep L)) s := by
  simp only [info_formula, output_entropy N.kraus (channel N w hw h) (inclusion N w hw)
    (inclusion_iso N w hw) (map_eq N w hw h)]

end CapacityPositivity.Padded
end
end

/- Positivity.Binary -/
section
/-!
# Two labels suffice for a strict information advantage

The information difference is the Jensen gap of the difference of the two
output entropies. If every two-state ensemble has nonpositive gap, the
function is convex on the set of density matrices. Finite Jensen then rules
out a strict advantage for any ensemble.
-/

noncomputable section
namespace CapacityPositivity.Telescoping

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo

variable {I O K B E : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype K]
  [Fintype B] [DecidableEq B] [Fintype E]

private def two (x y : DensityMatrix I) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) : Signals I where
  size := 2
  weight i := if i = 0 then a else b
  weight_nonneg i := by split <;> assumption
  weight_sum := by simp [Fin.sum_univ_two, hs]
  state i := if i = 0 then x else y
  state_mem _ := Set.mem_univ _

private theorem average_matrix (s : Signals I) :
    s.average.matrix = ∑ i, s.weight i • (s.state i).matrix := by
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Complex.coe_smul]

private theorem two_matrix (x y : DensityMatrix I) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : a + b = 1) :
    (two x y a b ha hb hs).average.matrix = a • x.matrix + b • y.matrix := by
  rw [average_matrix]
  change (∑ i : Fin 2, (if i = 0 then a else b) • (if i = 0 then x else y).matrix) = _
  simp [Fin.sum_univ_two]

/-- Jensen's inequality for arbitrary signals follows from the two-label case.
The ambient real vector space is the space of complex matrices. -/
theorem binary_jensen (f : DensityMatrix I → ℝ)
    (h : ∀ s : Signals I, s.size = 2 → f s.average ≤ ∑ i, s.weight i * f (s.state i))
    (e : Signals I) :
    f e.average ≤ ∑ i, e.weight i * f (e.state i) := by
  let g : Matrix I I ℂ → ℝ := Function.extend DensityMatrix.matrix f (fun _ => 0)
  have hg (ρ : DensityMatrix I) : g ρ.matrix = f ρ :=
    Function.Injective.extend_apply (fun _ _ he => DensityMatrix.ext he) _ _ _
  have hc : ConvexOn ℝ (Set.range (@DensityMatrix.matrix I _ _)) g := by
    constructor
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hs
      exact ⟨_, two_matrix x y ha hb hs⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hs
      rw [← two_matrix x y ha hb hs, hg, hg, hg]
      have hxy := h (two x y a b ha hb hs) rfl
      change _ ≤ ∑ i : Fin 2, (if i = 0 then a else b) * f (if i = 0 then x else y) at hxy
      simpa [Fin.sum_univ_two] using hxy
  have hj := hc.map_sum_le (p := fun i => (e.state i).matrix)
    (fun i _ => e.weight_nonneg i) e.weight_sum (fun i _ => ⟨e.state i, rfl⟩)
  rw [← average_matrix, hg] at hj
  simpa only [hg, smul_eq_mul] using hj

private theorem gap (N : KrausChannel I O K) (M : KrausChannel I B E) (e : Signals I) :
    info N e - info M e =
      ((N.output e.average).vonNeumann - (M.output e.average).vonNeumann) -
      ∑ i, e.weight i * ((N.output (e.state i)).vonNeumann - (M.output (e.state i)).vonNeumann) := by
  unfold info Ensemble.information
  rw [average_image, average_image]
  simp only [imageEnsemble, mul_sub, Finset.sum_sub_distrib]
  exact sub_sub_sub_comm _ _ _ _

/-- Any strict Holevo comparison on the given input has a two-label witness
on that same input space, for the same two channels. -/
theorem binary_witness (N : KrausChannel I O K) (M : KrausChannel I B E) (e : Signals I)
    (h : info M e < info N e) :
    ∃ s : Signals I, s.size = 2 ∧ info M s < info N s := by
  by_contra! hn
  let f := fun ρ => (N.output ρ).vonNeumann - (M.output ρ).vonNeumann
  have hb (s : Signals I) (hs : s.size = 2) :
      f s.average ≤ ∑ i, s.weight i * f (s.state i) := by
    have hd := sub_nonpos.mpr (hn s hs)
    rw [gap] at hd
    exact sub_nonpos.mp hd
  have hd := sub_pos.mpr h
  rw [gap] at hd
  exact hd.not_ge (sub_nonpos.mpr (binary_jensen f hb e))

theorem binary_private [DecidableEq K] (N : KrausChannel I O K) (e : Signals I)
    (h : 0 < privateDifference N e) :
    ∃ s : Signals I, s.size = 2 ∧ 0 < privateDifference N s := by
  obtain ⟨s, hs, hpos⟩ := binary_witness N N.complementary e (sub_pos.mp h)
  exact ⟨s, hs, sub_pos.mpr hpos⟩

/-- In a positive block with a helper satisfying the comparison, extract a
binary test on the first factor. Here the physical blocklength is `n+1`. -/
theorem parallel_binary_witness (T R : Channel) (n d : ℕ)
    (ht : T.output ≤ d) (kt : T.env ≤ d) (hr : R.output ≤ d) (kr : R.env ≤ d)
    (hR : Nonpositive R.kraus) (hp : 0 < (parallel T R).p n) :
    WitnessAt T.kraus (d ^ (2 * n + 1)) 2 := by
  rw [lt_p_iff] at hp
  simp only [zero_mul] at hp
  obtain ⟨e, he⟩ := hp
  obtain ⟨s, hs, h⟩ := binary_private _ e he
  have w := parallel_witness_at T R n d ht kt hr kr s h
  rw [hs] at w
  exact w.resolve_right fun hr' => (hR.through _).no_witness hr'.forget

end CapacityPositivity.Telescoping
end
end

/- Positivity.Balanced -/
section
/-!
# Public flags in the presence of a memory

The receiver sees the branch label and keeps the memory. The entropy of
the label cancels in the Holevo information. For a fair choice of one
channel and the complement of another, the two information differences
therefore enter with opposite signs.
-/

noncomputable section
namespace CapacityPositivity.Balanced

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
open Telescoping

variable {I O K L F : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

private def withMemory (p : FlagLaw F) (T : F → KrausChannel I O K)
    (L : Type) [Fintype L] [DecidableEq L] :
    Relabel ((flagged p T).tensor (keep L)) (flagged p (fun f => (T f).tensor (keep L))) where
  input := Equiv.refl _
  output := Equiv.prodAssoc _ _ _
  env := Equiv.prodAssoc _ _ _
  eq := by
    rintro ⟨⟨f,k⟩,u⟩ ⟨⟨g,o⟩,l⟩ ⟨i,x⟩
    change (flagged p T).kraus (f,k) (g,o) i * (keep L).kraus u l x =
      (flagged p (fun f => (T f).tensor (keep L))).kraus (f,k,u) (g,o,l) (i,x)
    rw [flagged_kraus, flagged_kraus]
    simp only [KrausChannel.tensor, Matrix.kronecker_apply]
    split <;> ring

/-- Reassociate the receiver and environment registers to expose the flag. -/
theorem entropy_with_memory (p : FlagLaw F) (T : F → KrausChannel I O K)
    (ρ : DensityMatrix (I × L)) :
    (((flagged p T).tensor (keep L)).output ρ).vonNeumann =
      shannon p.weight + ∑ f, p.weight f * (((T f).tensor (keep L)).output ρ).vonNeumann := by
  have h := (withMemory p T L).entropy ρ
  have he : ρ.reindex (withMemory p T L).input = ρ := DensityMatrix.ext rfl
  rw [he, entropy_flagged_output] at h
  exact h.symm

private theorem info_eq (N : KrausChannel I O K) (e : Signals I) :
    info N e = (N.output e.average).vonNeumann -
      ∑ i, e.weight i * (N.output (e.state i)).vonNeumann := by
  rw [info, Ensemble.information, average_image]
  rfl

/-- An input-independent public flag averages the branch informations. -/
theorem info_with_memory (p : FlagLaw F) (T : F → KrausChannel I O K) (e : Signals (I × L)) :
    info ((flagged p T).tensor (keep L)) e =
      ∑ f, p.weight f * info ((T f).tensor (keep L)) e := by
  simp only [info_eq, entropy_with_memory, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    e.weight_sum, one_mul, add_sub_add_left_eq_sub, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i f => e.weight i * (p.weight f *
      (((T f).tensor (keep L)).output (e.state i)).vonNeumann))]
  simp only [mul_left_comm (p.weight _)]

/-- A fair public bit. -/
def half : FlagLaw Bool := binaryFlag (1 / 2) (by constructor <;> norm_num)

/-- The two receiver branches are the output of M and the environment of N. -/
def mix (M : KrausChannel I O K) (N : KrausChannel I K O) :
    KrausChannel I (Bool × O) (Bool × K) :=
  flagged half (fun b => if b then M else N.complementary)

theorem info_mix (M : KrausChannel I O K) (N : KrausChannel I K O) (e : Signals (I × L)) :
    info ((mix M N).tensor (keep L)) e =
      (info (M.tensor (keep L)) e + info (N.complementary.tensor (keep L)) e) / 2 := by
  simp only [mix, info_with_memory, half, binaryFlag, Fintype.sum_bool, Bool.false_eq_true,
    if_false, if_true]
  ring

theorem difference_mix [DecidableEq K] (M : KrausChannel I O K) (N : KrausChannel I K O)
    (e : Signals (I × L)) :
    difference (mix M N) e =
      ((info (M.tensor (keep L)) e - info (N.tensor (keep L)) e) -
        (info (M.complementary.tensor (keep L)) e - info (N.complementary.tensor (keep L)) e)) / 2 := by
  rw [difference, info_mix, mix, flagged_complementary, info_with_memory]
  simp only [half, binaryFlag, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,
    show N.complementary.complementary = N from rfl]
  ring

end CapacityPositivity.Balanced
end
end

/- Positivity.PureSplit -/
section
/-!
# Complementing a channel across a pure state

The coefficient array has three indices, for the channel input and
two memories. Moving a memory to the opposite side changes the shape
of the array. After Stinespring dilation the two coefficient matrices
are transposes. The two physical reductions have equal entropy.
-/

noncomputable section
namespace CapacityPositivity.Split
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open CapacityPositivity.Telescoping
open scoped Matrix Kronecker

variable {I O K L F : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]

omit [DecidableEq O] [DecidableEq K] in
theorem map_entry (N : KrausChannel I O K) (X : Matrix (I × L) (I × L) ℂ)
    (b c : O) (l u : L) :
    (N.tensor (keep L)).map X (b,l) (c,u) =
      N.map (X.submatrix (fun i => (i,l)) (fun i => (i,u))) b c := by
  simp [KrausChannel.map, KrausChannel.tensor, keep, KrausChannel.identity,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ)]

def flip (A : Matrix (I × L) F ℂ) : Matrix (I × F) L ℂ :=
  Matrix.of fun p l => A (p.1,l) p.2

omit [DecidableEq I] [DecidableEq L] [DecidableEq F] in
theorem flip_trace (A : Matrix (I × L) F ℂ) :
    (flip A * (flip A)ᴴ).trace = (A * Aᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, flip, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def other (A : Matrix (I × L) F ℂ) (h : (A * Aᴴ).trace = 1) : DensityMatrix (I × F) :=
  bipartiteLeft (flip A) ((flip_trace A).trans h)

def dilate (N : KrausChannel I O K) (A : Matrix (I × L) F ℂ) : Matrix (O × L) (K × F) ℂ :=
  Matrix.of fun p q => ∑ i, N.kraus q.1 p.1 i * A (i,p.2) q.2

omit [DecidableEq O] [DecidableEq K] [DecidableEq F] in
theorem dilate_map (N : KrausChannel I O K) (A : Matrix (I × L) F ℂ) :
    (N.tensor (keep L)).map (A * Aᴴ) = dilate N A * (dilate N A)ᴴ := by
  ext ⟨b,l⟩ ⟨c,u⟩ : 1
  rw [Matrix.mul_apply, map_entry, KrausChannel.map, Matrix.sum_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, dilate,
    Matrix.of_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem pure_split (N : KrausChannel I O K) (A : Matrix (I × L) F ℂ)
    (h : (A * Aᴴ).trace = 1) :
    ((N.complementary.tensor (keep L)).output (bipartiteLeft A h)).vonNeumann =
      ((N.tensor (keep F)).output (other A h)).vonNeumann := by
  let G := dilate N.complementary A
  have hl : ((N.complementary.tensor (keep L)).output (bipartiteLeft A h)).matrix =
      G * Gᴴ := dilate_map _ _
  have hn : (G * Gᴴ).trace = 1 := by rw [← hl, DensityMatrix.normalized]
  have left : (N.complementary.tensor (keep L)).output (bipartiteLeft A h) =
      bipartiteLeft G hn := DensityMatrix.ext hl
  have right : (N.tensor (keep F)).output (other A h) =
      (bipartiteRight G hn).conjugate := by
    apply DensityMatrix.ext
    refine (dilate_map N (flip A)).trans ?_
    change Gᵀ * Gᵀᴴ = (Gᴴ * G)ᵀ
    rw [Matrix.transpose_mul]
    rfl
  rw [left, right, bipartite_physical_reductions_entropy_eq]

end CapacityPositivity.Split
end
end

/- Positivity.Mask -/
section
/-!
# A classical label for dephasing one reference register

Choose an independent random sign for each basis vector of `R`. The
uniform average kills the off-diagonal blocks of `R`. Every individual
choice is a unitary on the memory and commutes with the channel on `I`.
Consequently the same finite ensemble works for all channel outputs.
-/

noncomputable section
namespace CapacityPositivity.Mask
open Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open Telescoping
open scoped Matrix

variable {I R L O K : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype L] [DecidableEq L] [Fintype O] [DecidableEq O] [Fintype K]

private def phase (s : R → Bool) (r : R) : ℂ := if s r then -1 else 1

omit [Fintype R] [DecidableEq R] in
private theorem phase_star (s : R → Bool) (r : R) : star (phase s r) = phase s r := by
  unfold phase
  split <;> simp

omit [Fintype R] [DecidableEq R] in
private theorem phase_cancel (s : R → Bool) (r : R) (z : ℂ) :
    phase s r * z * phase s r = z := by
  unfold phase
  split <;> simp

private def toggle (r : R) : Equiv.Perm (R → Bool) :=
  let f (s : R → Bool) (t : R) := if t = r then !(s t) else s t
  have hf : Function.Involutive f := by
    intro s
    funext t
    by_cases h : t = r <;> simp [f, h]
  ⟨f, f, hf, hf⟩

/-- Pair each sign assignment with the one that flips just the first index. -/
private theorem offdiag_sum {r t : R} (h : r ≠ t) (w z : ℂ) :
    ∑ s : R → Bool, w * (phase s r * z * phase s t) = 0 := by
  let f (s : R → Bool) := w * (phase s r * z * phase s t)
  have hflip (s : R → Bool) : f (toggle r s) = -f s := by
    have ha : phase (toggle r s) r = -phase s r := by
      cases hh : s r <;> simp [phase, toggle, hh]
    have hb : phase (toggle r s) t = phase s t := by simp [phase, toggle, h.symm]
    simp only [f, ha, hb, neg_mul, mul_neg]
  have he := Equiv.sum_comp (toggle r) f
  simp only [hflip, Finset.sum_neg_distrib] at he
  have hz : (2 : ℂ) * (∑ s, f s) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

/-- The unitary changes signs on the middle factor alone. -/
private def maskUnitary (I L : Type) [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (s : R → Bool) : unitary (Matrix (I × R × L) (I × R × L) ℂ) :=
  let u (i : I × R × L) := phase s i.2.1
  ⟨Matrix.diagonal u, by
    have hu : star u = u := funext fun _ => phase_star _ _
    have hsq : (fun i => u i * u i) = fun _ => (1 : ℂ) := by
      funext i
      simpa only [u, mul_one] using phase_cancel s i.2.1 1
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, hu,
      Matrix.diagonal_mul_diagonal, hsq, Matrix.diagonal_one]
    exact ⟨rfl, rfl⟩⟩

private theorem rotate_entry (ρ : DensityMatrix (I × R × L)) (s : R → Bool)
    (i : I) (r : R) (l : L) (i' : I) (r' : R) (l' : L) :
    (ρ.unitaryConjugate (maskUnitary I L s)).matrix (i,r,l) (i',r',l') =
      phase s r * ρ.matrix (i,r,l) (i',r',l') * phase s r' := by
  let u (a : I × R × L) := phase s a.2.1
  change (Matrix.diagonal u * ρ.matrix * (Matrix.diagonal u)ᴴ) (i,r,l) (i',r',l') = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  exact congrArg (fun a => phase s r * ρ.matrix (i,r,l) (i',r',l') * a) (phase_star s r')

private def label (R : Type) [Fintype R] [DecidableEq R] :
    Fin (Fintype.card (R → Bool)) ≃ (R → Bool) := (Fintype.equivFin _).symm

/-- The label, probabilities and transformed inputs are independent of the channel. -/
def ensemble (ρ : DensityMatrix (I × R × L)) : Signals (I × R × L) where
  size := Fintype.card (R → Bool)
  weight _ := 1 / (Fintype.card (R → Bool) : ℝ)
  weight_nonneg _ := by positivity
  weight_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  state k := ρ.unitaryConjugate (maskUnitary I L (label R k))
  state_mem _ := Set.mem_univ _

/-- Dephasing of `R` implemented by a finite mixture of diagonal unitaries. -/
def dephase (ρ : DensityMatrix (I × R × L)) : DensityMatrix (I × R × L) := (ensemble ρ).average

theorem dephase_entry (ρ : DensityMatrix (I × R × L))
    (i : I) (r : R) (l : L) (i' : I) (r' : R) (l' : L) :
    (dephase ρ).matrix (i,r,l) (i',r',l') =
      if r = r' then ρ.matrix (i,r,l) (i',r',l') else 0 := by
  let w : ℂ := ((1 / (Fintype.card (R → Bool) : ℝ) : ℝ) : ℂ)
  let z := ρ.matrix (i,r,l) (i',r',l')
  have h : (dephase ρ).matrix (i,r,l) (i',r',l') =
      ∑ s : R → Bool, w * (phase s r * z * phase s r') := by
    rw [dephase, Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply]
    refine Fintype.sum_equiv (label R) _ _ fun k => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact congrArg (w * ·) (rotate_entry ρ (label R k) i r l i' r' l')
  rw [h]
  split
  next he =>
    rw [← he]
    simp only [phase_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [w, z, ← he, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    field_simp
  next he => exact offdiag_sum he w z

private theorem intertwines (N : KrausChannel I O K) (s : R → Bool) (k : K × Unit) :
    (N.tensor (keep (R × L))).kraus k *
        (maskUnitary I L s : Matrix (I × R × L) (I × R × L) ℂ) =
      (maskUnitary O L s : Matrix (O × R × L) (O × R × L) ℂ) *
        (N.tensor (keep (R × L))).kraus k := by
  ext ⟨o,r,l⟩ ⟨i,t,m⟩ : 1
  simp only [maskUnitary, Matrix.mul_diagonal, Matrix.diagonal_mul, KrausChannel.tensor,
    Matrix.kronecker_apply, keep, KrausChannel.identity, Matrix.one_apply]
  by_cases h : (r,l) = (t,m)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [mul_comm]
  · simp [h]

private theorem output_rotate (N : KrausChannel I O K) (ρ : DensityMatrix (I × R × L))
    (s : R → Bool) :
    (N.tensor (keep (R × L))).output (ρ.unitaryConjugate (maskUnitary I L s)) =
      ((N.tensor (keep (R × L))).output ρ).unitaryConjugate (maskUnitary O L s) := by
  let U : Matrix (I × R × L) (I × R × L) ℂ := maskUnitary I L s
  let V : Matrix (O × R × L) (O × R × L) ℂ := maskUnitary O L s
  let T := N.tensor (keep (R × L))
  have h (k : K × Unit) : T.kraus k * U = V * T.kraus k := intertwines N s k
  apply DensityMatrix.ext
  change T.map (U * ρ.matrix * Uᴴ) = V * T.map ρ.matrix * Vᴴ
  rw [KrausChannel.map, KrausChannel.map, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh := congrArg Matrix.conjTranspose (h k)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hh
  simp only [Matrix.mul_assoc]
  rw [hh, ← Matrix.mul_assoc (T.kraus k) U, h, Matrix.mul_assoc]

/-- The same classical label works simultaneously for every channel on `I`. -/
theorem info_ensemble (ρ : DensityMatrix (I × R × L)) (N : KrausChannel I O K) :
    info (N.tensor (keep (R × L))) (ensemble ρ) =
      ((N.tensor (keep (R × L))).output (dephase ρ)).vonNeumann -
        ((N.tensor (keep (R × L))).output ρ).vonNeumann := by
  let T := N.tensor (keep (R × L))
  have hstate (k : Fin (ensemble ρ).size) :
      (T.output ((ensemble ρ).state k)).vonNeumann = (T.output ρ).vonNeumann := by
    change ((N.tensor (keep (R × L))).output
      (ρ.unitaryConjugate (maskUnitary I L (label R k)))).vonNeumann = _
    rw [output_rotate, DensityMatrix.unitaryConjugate_entropy]
  rw [info, Ensemble.information, average_image]
  change (T.output (dephase ρ)).vonNeumann -
    (∑ k, (ensemble ρ).weight k * (T.output ((ensemble ρ).state k)).vonNeumann) = _
  simp only [hstate, ← Finset.sum_mul, (ensemble ρ).weight_sum, one_mul]
  rfl

end CapacityPositivity.Mask
end
end

/- Positivity.Label -/
section
/-!
# A classical comparison for the complementary term

A purification of the mean input stores a coherent copy of the ensemble
label. Independent random signs remove only the off-diagonal label blocks.
Each remaining block is a purification of a signal. The resulting Holevo
information is the entropy of the label minus the complementary Holevo
information, for every channel on the input with the same memory.
-/

noncomputable section
namespace CapacityPositivity.Split
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open CapacityPositivity.Telescoping
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

def root (ρ : DensityMatrix I) : Matrix I I ℂ := CFC.sqrt ρ.matrix

theorem root_gram (ρ : DensityMatrix I) : root ρ * (root ρ)ᴴ = ρ.matrix := by
  have hs : (root ρ)ᴴ = root ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  rw [hs]
  exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg

def columns (s : Signals I) : Matrix I (Fin s.size × I) ℂ :=
  Matrix.of fun i p => (Real.sqrt (s.weight p.1) : ℂ) * root (s.state p.1) i p.2

theorem scale_weight (s : Signals I) (x : Fin s.size) (a b : ℂ) :
    (Real.sqrt (s.weight x) : ℂ) * a * star ((Real.sqrt (s.weight x) : ℂ) * b) =
      (s.weight x : ℂ) * (a * star b) := by
  rw [star_mul, show star (↑(Real.sqrt (s.weight x)) : ℂ) = _ from Complex.conj_ofReal _]
  have h : (Real.sqrt (s.weight x) : ℂ) ^ 2 = (s.weight x : ℂ) := by
    exact_mod_cast Real.sq_sqrt (s.weight_nonneg x)
  linear_combination a * star b * h

theorem columns_gram (s : Signals I) : columns s * (columns s)ᴴ = s.average.matrix := by
  ext i j : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Ensemble.average, DensityMatrix.mixture_matrix,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.conjTranspose_apply, columns, Matrix.of_apply, scale_weight,
    ← Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  rw [← root_gram (s.state x), Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]

def source (s : Signals (I × L)) : DensityMatrix (I × Fin s.size × (I × L)) :=
  other (columns s) (by rw [columns_gram, DensityMatrix.normalized])

def side (ρ : DensityMatrix (I × L)) : DensityMatrix (I × (I × L)) :=
  other (root ρ) (by rw [root_gram, DensityMatrix.normalized])

theorem source_diag (s : Signals (I × L)) (x : Fin s.size) (i j : I) (f g : I × L) :
    (source s).matrix (i,x,f) (j,x,g) =
      (s.weight x : ℂ) * (side (s.state x)).matrix (i,f) (j,g) := by
  simp only [source, side, other, bipartiteLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flip, columns, Matrix.of_apply, scale_weight, Finset.mul_sum]

theorem side_entropy (N : KrausChannel I O K) (ρ : DensityMatrix (I × L)) :
    ((N.tensor (keep (I × L))).output (side ρ)).vonNeumann =
      ((N.complementary.tensor (keep L)).output ρ).vonNeumann := by
  have h : (root ρ * (root ρ)ᴴ).trace = 1 := by rw [root_gram, DensityMatrix.normalized]
  have eq : bipartiteLeft (root ρ) h = ρ := DensityMatrix.ext (root_gram _)
  exact (pure_split N _ h).symm.trans (by rw [eq])

theorem source_entropy (N : KrausChannel I O K) (s : Signals (I × L)) :
    ((N.tensor (keep (Fin s.size × I × L))).output (source s)).vonNeumann =
      ((N.complementary.tensor (keep L)).output s.average).vonNeumann := by
  have h : (columns s * (columns s)ᴴ).trace = 1 := by rw [columns_gram, DensityMatrix.normalized]
  have eq : bipartiteLeft (columns s) h = s.average := DensityMatrix.ext (columns_gram _)
  exact (pure_split N _ h).symm.trans (by rw [eq])

omit [DecidableEq K] in
theorem dephased_entropy (N : KrausChannel I O K) (s : Signals (I × L)) :
    ((N.tensor (keep (Fin s.size × I × L))).output (Mask.dephase (source s))).vonNeumann =
      shannon s.weight + ∑ x, s.weight x *
        ((N.tensor (keep (I × L))).output (side (s.state x))).vonNeumann := by
  let e : O × (Fin s.size × I × L) ≃ Fin s.size × (O × I × L) :=
    ⟨fun p => (p.2.1,p.1,p.2.2), fun p => (p.2.1,p.1,p.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [← DensityMatrix.reindex_entropy _ e]
  apply FlagEntropy.entropy_of_flags s.weight s.weight_nonneg s.weight_sum
    (fun x => (N.tensor (keep (I × L))).output (side (s.state x)))
  · rintro x ⟨b,f⟩ ⟨c,g⟩
    change (N.tensor (keep (Fin s.size × I × L))).map (Mask.dephase (source s)).matrix (b,x,f) (c,x,g) =
      (s.weight x : ℂ) * (N.tensor (keep (I × L))).map (side (s.state x)).matrix (b,f) (c,g)
    have eq : (Mask.dephase (source s)).matrix.submatrix (fun i => (i,x,f)) (fun j => (j,x,g)) =
        (s.weight x : ℂ) • (side (s.state x)).matrix.submatrix (fun i => (i,f)) (fun i => (i,g)) := by
      ext i j : 1
      simp only [Matrix.submatrix_apply, Mask.dephase_entry, if_true, source_diag, Matrix.smul_apply,
        smul_eq_mul]
    rw [map_entry, eq, KrausChannel.map_smul, Matrix.smul_apply, smul_eq_mul, map_entry]
  · rintro x y h ⟨b,f⟩ ⟨c,g⟩
    change (N.tensor (keep (Fin s.size × I × L))).map (Mask.dephase (source s)).matrix
      (b,x,f) (c,y,g) = 0
    have eq : (Mask.dephase (source s)).matrix.submatrix (fun i => (i,x,f)) (fun j => (j,y,g)) =
        0 := by
      ext i j : 1
      simp only [Matrix.submatrix_apply, Mask.dephase_entry, if_neg h, Matrix.zero_apply]
    rw [map_entry, eq, KrausChannel.map_zero, Matrix.zero_apply]

def masked (s : Signals (I × L)) : Signals (I × Fin s.size × I × L) :=
  Mask.ensemble (source s)

theorem masked_info (N : KrausChannel I O K) (s : Signals (I × L)) :
    info (N.tensor (keep (Fin s.size × I × L))) (masked s) =
      shannon s.weight - info (N.complementary.tensor (keep L)) s := by
  rw [masked, Mask.info_ensemble, dephased_entropy, source_entropy, info, Ensemble.information,
    average_image]
  simp_rw [side_entropy]
  change _ + _ - _ = _ - (_ - ∑ i, s.weight i *
    ((N.complementary.tensor (keep L)).output (s.state i)).vonNeumann)
  ring

end CapacityPositivity.Split
end
end

/- Positivity.Helper -/
section
/-!
# The symmetric qubit helper

The rational isometry sends the vacuum to the vacuum. An excitation goes
to exactly one of two parties and to one of two excited levels. A single
excitation in a block of `n+1` inputs carries an entire `n+1` dimensional
register. The proofs below use the actual Kraus tensor powers.
-/

noncomputable section
namespace CapacityPositivity.Helper

open Noncomputability
open Nonadditivity Channels RegularizedHolevo
open scoped Matrix

/-- The coefficient of receiver `x` and environment `e` on input `a`. -/
def amplitude (x e : Fin 3) (a : Fin 2) : ℚ :=
  if a = 0 then (if x = 0 ∧ e = 0 then 1 else 0)
  else if (x = 0 ∧ e ≠ 0) ∨ (x ≠ 0 ∧ e = 0) then 1 / 2 else 0

def helper : KrausChannel (Fin 2) (Fin 3) (Fin 3) where
  kraus e := Matrix.of fun x a => (amplitude x e a : ℂ)
  complete := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fin.sum_univ_succ, amplitude]

def asChannel (N : KrausChannel (Fin 2) (Fin 3) (Fin 3)) : Channel where
  input := 2
  output := 3
  env := 3
  input_pos := by decide
  output_pos := by decide
  kraus := N

private theorem map_unit {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    (N : KrausChannel I O K) (i j : I) (x y : O) :
    N.map (Matrix.single i j 1) x y = ∑ e, N.kraus e x i * star (N.kraus e y j) := by
  rw [KrausChannel.map, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

theorem helper_rational : (asChannel helper).realRationalChoi := by
  change ∀ i j : Fin 2, ∀ x y : Fin 3, ∃ z : ℚ, helper.map (Matrix.single i j 1) x y = (z : ℂ)
  intro i j x y
  refine ⟨∑ e : Fin 3, amplitude x e i * amplitude y e j, ?_⟩
  rw [map_unit]
  simp [helper]

theorem helper_symmetric : helper.complementary = helper := by
  apply KrausChannel.ext
  funext e
  ext x i : 1
  change (amplitude e x i : ℂ) = (amplitude x e i : ℂ)
  simp only [amplitude, and_comm, or_comm]

theorem symmetric_power (n : ℕ) :
    (positiveTensorPower helper n).complementary = positiveTensorPower helper n := by
  induction n with
  | zero => exact helper_symmetric
  | succ n ih =>
    change (positiveTensorPower helper n).complementary.tensor helper.complementary =
      (positiveTensorPower helper n).tensor helper
    rw [ih, helper_symmetric]

theorem private_zero (n : ℕ) (e : Channel.Signals (PositiveTensorIndex (Fin 2) n)) :
    Channel.privateDifference (positiveTensorPower helper n) e = 0 := by
  rw [Channel.privateDifference, symmetric_power, sub_self]

/-- Convert an indexed word to the nested index used for tensor powers. -/
def word {α : Type} : (n : ℕ) → (Fin (n+1) → α) → PositiveTensorIndex α n
  | 0, w => w 0
  | n+1, w => (word n (fun i => w i.succ), w 0)

theorem word_injective {α : Type} (n : ℕ) : Function.Injective (word (α := α) n) := by
  induction n with
  | zero =>
    intro u v h
    funext i
    fin_cases i
    exact h
  | succ n ih =>
    intro u v h
    change (word n (fun i => u i.succ), u 0) = (word n (fun i => v i.succ), v 0) at h
    funext i
    cases i using Fin.cases with
    | zero => exact congrArg Prod.snd h
    | succ i => exact congrFun (ih (congrArg Prod.fst h)) i

theorem word_surjective {α : Type} (n : ℕ) : Function.Surjective (word (α := α) n) := by
  induction n with
  | zero => exact fun a => ⟨fun _ => a, rfl⟩
  | succ n ih =>
    rintro ⟨a,b⟩
    obtain ⟨w,rfl⟩ := ih a
    exact ⟨Fin.cons b w, by simp [word]; rfl⟩

/-- One use per coordinate, including phase coherence between different positions. -/
theorem power_amplitude (n : ℕ) (x y : Fin (n+1) → Fin 3) (a : Fin (n+1) → Fin 2) :
    (positiveTensorPower helper n).kraus (word n y) (word n x) (word n a) =
      ∏ i, (amplitude (x i) (y i) (a i) : ℂ) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_one]
    rfl
  | succ n ih =>
    change (positiveTensorPower helper n).kraus (word n (fun i => y i.succ))
      (word n (fun i => x i.succ)) (word n (fun i => a i.succ)) *
        (amplitude (x 0) (y 0) (a 0) : ℂ) = _
    rw [Fin.prod_univ_succ, ih, mul_comm]

variable {n : ℕ}

def pulse {α : Type} [Zero α] (j : Fin (n+1)) (a : α) : PositiveTensorIndex α n :=
  word n fun k => if k = j then a else 0

def vacuum (n : ℕ) : PositiveTensorIndex (Fin 3) n := word n fun _ => 0

def input (j : Fin (n+1)) := pulse j (1 : Fin 2)

private theorem pulse_zero (j : Fin (n+1)) : pulse j (0 : Fin 3) = vacuum n := by
  simp [pulse, vacuum]

private theorem pulse_eq {α : Type} [Zero α] (i j : Fin (n+1)) (a b : α) (ha : a ≠ 0) :
    pulse i a = pulse j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have he := congrFun (word_injective n h) i
    by_cases hij : i = j
    · subst j
      exact ⟨rfl, by simpa using he⟩
    · simp [hij, ha] at he
  · rintro ⟨rfl, rfl⟩
    rfl

theorem input_injective (n : ℕ) : Function.Injective (input (n := n)) := by
  intro i j h
  exact ((pulse_eq i j 1 1 (one_ne_zero : (1 : Fin 2) ≠ 0)).mp h).1

private theorem pulse_same (i : Fin (n+1)) (a b : Fin 3) : pulse i a = pulse i b ↔ a = b := by
  exact ⟨fun h => by simpa using congrFun (word_injective n h) i, congrArg (pulse i)⟩

private theorem pulse_vacuum (i : Fin (n+1)) (a : Fin 3) : pulse i a = vacuum n ↔ a = 0 := by
  rw [← pulse_zero i, pulse_same]

abbrev Out (n : ℕ) := PositiveTensorIndex (Fin 3) n

def ground (x : Out n) : ℂ := if x = vacuum n then 1 else 0

def pair (i : Fin (n+1)) (x : Out n) : ℂ :=
  (if x = pulse i 1 then 1 else 0) + (if x = pulse i 2 then 1 else 0)

private theorem no_support {j k : Fin (n+1)} {x : Fin (n+1) → Fin 3}
    (hk : k ≠ j) (hx : x k ≠ 0) :
    ground (word n x) = 0 ∧ pair j (word n x) = 0 := by
  have he (u : Fin 3) : word n x ≠ pulse j u := by
    intro h
    apply hx
    simpa [hk] using congrFun (word_injective n h) k
  simp [ground, pair, ← pulse_zero j, he]

/-- All nonzero coefficients come from the four allowed placements of the excitation. -/
theorem encoded_amplitude (j : Fin (n+1)) (x y : Out n) :
    (positiveTensorPower helper n).kraus y x (input j) =
      (pair j x * ground y + ground x * pair j y) / 2 := by
  obtain ⟨x, rfl⟩ := word_surjective n x
  obtain ⟨y, rfl⟩ := word_surjective n y
  unfold input pulse
  rw [power_amplitude]
  by_cases h : ∀ k, k ≠ j → x k = 0 ∧ y k = 0
  · rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · have hx : word n x = pulse j (x j) := by
        apply congrArg (word n)
        funext k
        by_cases hk : k = j
        · simp [hk]
        · simp [hk, (h k hk).1]
      have hy : word n y = pulse j (y j) := by
        apply congrArg (word n)
        funext k
        by_cases hk : k = j
        · simp [hk]
        · simp [hk, (h k hk).2]
      rw [hx, hy]
      simp only [ground, pair, pulse_same, pulse_vacuum, if_true]
      generalize x j = a
      generalize y j = b
      fin_cases a <;> fin_cases b <;> norm_num [amplitude] <;> decide
    · intro k _ hk
      simp [hk, amplitude, (h k hk).1, (h k hk).2]
  · push Not at h
    obtain ⟨k, hk, h⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k)]
    · by_cases hx : x k = 0
      · obtain ⟨a,b⟩ := no_support hk (h hx)
        simp [a,b]
      · obtain ⟨a,b⟩ := no_support hk hx
        simp [a,b]
    · simp [hk, amplitude]
      exact h

/-- The input isometry puts the sole excited qubit at the label position. -/
def encoder (n : ℕ) : Matrix (PositiveTensorIndex (Fin 2) n) (Fin (n+1)) ℂ :=
  Matrix.of fun x i => if x = input i then 1 else 0

def root : ℂ := (Real.sqrt 2 : ℝ)

private theorem root_mul : root * root = 2 := by
  rw [root, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem star_root : star root = root := by simp [root]

/-- The receiver keeps a coherent superposition of the two excited qutrit levels. -/
def excitation (n : ℕ) : Matrix (Out n) (Fin (n+1)) ℂ :=
  Matrix.of fun x j => pair j x / root

private theorem star_pair (j : Fin (n+1)) (x : Out n) : star (pair j x) = pair j x := by
  unfold pair
  split_ifs <;> simp

private theorem star_ground (x : Out n) : star (ground x) = ground x := by
  simp [ground, apply_ite]

private theorem ground_pair (j : Fin (n+1)) : pair j (vacuum n) = 0 := by
  have hl : vacuum n ≠ pulse j 1 := Ne.symm (fun h => one_ne_zero ((pulse_vacuum j _).mp h))
  have hr : vacuum n ≠ pulse j 2 :=
    Ne.symm (fun h => (by decide : (2 : Fin 3) ≠ 0) ((pulse_vacuum j _).mp h))
  simp [pair, hl, hr]

private theorem gram_pair (i j : Fin (n+1)) :
    ∑ x, pair i x * pair j x = if i = j then (2 : ℂ) else 0 := by
  have sum_pair (f : Out n → ℂ) : ∑ x, pair i x * f x = f (pulse i 1) + f (pulse i 2) := by
    simp [pair, add_mul, ite_mul, Finset.sum_add_distrib]
  rw [sum_pair]
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [pair, pulse_eq i j 1 _ h1, pulse_eq i j 2 _ h2]
  by_cases h : i = j <;> simp [h12, h12.symm, h, one_add_one_eq_two]

theorem encoder_isometry (n : ℕ) : (encoder n)ᴴ * encoder n = 1 := by
  ext i j : 1
  simp [encoder, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite,
    (input_injective n).eq_iff]
  split <;> grind

private theorem excitation_product (i j : Fin (n+1)) (x y : Out n) :
    excitation n x i * star (excitation n y j) = (pair i x * pair j y) / 2 := by
  simp only [excitation, Matrix.of_apply, star_div₀, star_root, star_pair, div_mul_div_comm, root_mul]

theorem excitation_isometry (n : ℕ) : (excitation n)ᴴ * excitation n = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, mul_comm (star _), excitation_product, ← Finset.sum_div,
    gram_pair, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

theorem excitation_vacuum (j : Fin (n+1)) : excitation n (vacuum n) j = 0 := by
  simp [excitation, ground_pair]

/-- The Stinespring image is the equally weighted superposition of delivery
to the receiver and delivery to the environment. -/
theorem encode_stinespring (j : Fin (n+1)) (x y : Out n) :
    (positiveTensorPower helper n).stinespring (x,y) (input j) =
      (excitation n x j * ground y + ground x * excitation n y j) / (Real.sqrt 2 : ℂ) := by
  change (positiveTensorPower helper n).kraus y x (input j) =
    (_ + _) / root
  rw [encoded_amplitude]
  simp only [excitation, Matrix.of_apply, div_mul_eq_mul_div, mul_div_assoc', ← add_div, div_div,
    root_mul]

private theorem sandwich_unit {I O : Type} [Fintype I] [DecidableEq I]
    (A : Matrix O I ℂ) (i j : I) (x y : O) :
    (A * Matrix.single i j (1 : ℂ) * Aᴴ) x y = A x i * star (A y j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

private theorem encoded_unit (i j : Fin (n+1)) :
    encoder n * Matrix.single i j (1 : ℂ) * (encoder n)ᴴ = Matrix.single (input i) (input j) 1 := by
  ext x y : 1
  rw [sandwich_unit]
  simp only [encoder, Matrix.of_apply, Matrix.single_apply]
  split_ifs <;> simp_all

private theorem ground_unit (x y : Out n) :
    Matrix.single (vacuum n) (vacuum n) (1 : ℂ) x y = ground x * ground y := by
  simp only [Matrix.single_apply, ground]
  split_ifs <;> simp_all

private theorem erased_entry (i j : Fin (n+1)) (x y : Out n) :
    (positiveTensorPower helper n).map (Matrix.single (input i) (input j) 1) x y =
      (1/2 : ℂ) * (excitation n x i * star (excitation n y j) +
        (if i = j then 1 else 0) * (ground x * ground y)) := by
  have h0 : ∑ z : Out n, ground z * ground z = 1 := by simp [ground]
  have hj (u : Fin (n+1)) : ∑ z : Out n, ground z * pair u z = 0 := by
    simp [ground, ite_mul, ground_pair]
  rw [map_unit, excitation_product]
  calc
    _ = ∑ z : Out n,
        ((pair i x * pair j y) * (ground z * ground z) +
         (ground x * pair j y) * (ground z * pair i z) +
         (pair i x * ground y) * (ground z * pair j z) +
         (ground x * ground y) * (pair i z * pair j z)) / 4 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [encoded_amplitude, star_div₀, star_add, star_mul, star_pair, star_ground,
        star_ofNat]
      ring
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h0, hj, gram_pair]
      split <;> ring

private theorem erased_unit (i j : Fin (n+1)) :
    (positiveTensorPower helper n).map
        (encoder n * Matrix.single i j (1 : ℂ) * (encoder n)ᴴ) =
      (1/2 : ℂ) • (excitation n * Matrix.single i j (1 : ℂ) * (excitation n)ᴴ +
        (Matrix.single i j (1 : ℂ)).trace • Matrix.single (vacuum n) (vacuum n) 1) := by
  rw [encoded_unit]
  ext x y : 1
  rw [erased_entry, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    sandwich_unit, ground_unit]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- Exact half-erasure on every matrix, including off-diagonal matrix units. -/
theorem half_erasure (n : ℕ) (X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    (positiveTensorPower helper n).map (encoder n * X * (encoder n)ᴴ) =
      (1/2 : ℂ) • (excitation n * X * (excitation n)ᴴ +
        X.trace • Matrix.single (vacuum n) (vacuum n) 1) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    simp only [Matrix.mul_add, Matrix.add_mul, KrausChannel.map_add, hX, hY, Matrix.trace_add,
      add_smul, smul_add]
    abel
  | h_std_basis i j c =>
    have he : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, Matrix.mul_smul, Matrix.smul_mul, KrausChannel.map_smul, erased_unit,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_assoc, ← smul_add, smul_comm]

section Spectator

open scoped Kronecker
variable {S I O K : Type} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype O] [Fintype K]

/-- Keep both spectator indices fixed, allowing off-diagonal spectator coherences. -/
def block (X : Matrix (S × I) (S × I) ℂ) (a b : S) : Matrix I I ℂ :=
  Matrix.of fun i j => X (a,i) (b,j)

omit [DecidableEq I] [Fintype O] in
private theorem block_sandwich (A : Matrix O I ℂ) (X : Matrix (S × I) (S × I) ℂ) (a b : S) :
    let V := (1 : Matrix S S ℂ) ⊗ₖ A
    block (V * X * Vᴴ) a b = A * block X a b * Aᴴ := by
  dsimp only
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext i j : 1
  simp [block, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, mul_ite]

private theorem block_amplify (N : KrausChannel I O K)
    (X : Matrix (S × I) (S × I) ℂ) (a b : S) :
    block ((N.amplify S).map X) a b = N.map (block X a b) := by
  have h : (N.amplify S).map X =
      ∑ e : K, ((1 : Matrix S S ℂ) ⊗ₖ N.kraus e) * X * ((1 : Matrix S S ℂ) ⊗ₖ N.kraus e)ᴴ := by
    simp only [KrausChannel.amplify, KrausChannel.map, KrausChannel.tensor,
      KrausChannel.identity, Fintype.sum_prod_type, Fintype.sum_unique]
  rw [h, KrausChannel.map]
  ext i j : 1
  simp only [block, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun e _ => congrArg (fun M => M i j) (block_sandwich (N.kraus e) X a b)

/-- Half-erasure holds block by block for an arbitrary finite spectator,
even when the input and spectator are entangled. -/
theorem half_erasure_amplify (n : ℕ)
    (X : Matrix (S × Fin (n+1)) (S × Fin (n+1)) ℂ) (a b : S) :
    let V := (1 : Matrix S S ℂ) ⊗ₖ encoder n
    block (((positiveTensorPower helper n).amplify S).map (V * X * Vᴴ)) a b =
      (1/2 : ℂ) • (excitation n * block X a b * (excitation n)ᴴ +
        (block X a b).trace • Matrix.single (vacuum n) (vacuum n) 1) := by
  dsimp only
  rw [block_amplify, block_sandwich, half_erasure]

end Spectator

open scoped Kronecker

/-- The fixed real rational helper realizes exact half-erasure of every finite
register on a single-excitation subspace, with identical complementary channel. -/
theorem exact_helper :
    ∃ N : KrausChannel (Fin 2) (Fin 3) (Fin 3),
      (∀ x e a, N.stinespring (x,e) a = (amplitude x e a : ℂ)) ∧
      (asChannel N).realRationalChoi ∧
      ∀ n : ℕ, (positiveTensorPower N n).complementary = positiveTensorPower N n ∧
        (∀ e, Channel.privateDifference (positiveTensorPower N n) e = 0) ∧
        (encoder n)ᴴ * encoder n = 1 ∧ (excitation n)ᴴ * excitation n = 1 ∧
        (∀ j, excitation n (vacuum n) j = 0) ∧
        (∀ (j : Fin (n+1)) (x y : Out n),
          (positiveTensorPower N n).stinespring (x,y) (input j) =
            (excitation n x j * ground y + ground x * excitation n y j) / (Real.sqrt 2 : ℂ)) ∧
        (∀ X : Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
          (positiveTensorPower N n).map (encoder n * X * (encoder n)ᴴ) =
            (1/2 : ℂ) • (excitation n * X * (excitation n)ᴴ +
              X.trace • Matrix.single (vacuum n) (vacuum n) 1)) ∧
        ∀ (S : Type) [Fintype S] [DecidableEq S]
          (X : Matrix (S × Fin (n+1)) (S × Fin (n+1)) ℂ) (a b : S),
          let V := (1 : Matrix S S ℂ) ⊗ₖ encoder n
          block (((positiveTensorPower N n).amplify S).map (V * X * Vᴴ)) a b =
            (1/2 : ℂ) • (excitation n * block X a b * (excitation n)ᴴ +
              (block X a b).trace • Matrix.single (vacuum n) (vacuum n) 1) :=
  ⟨helper, fun _ _ _ => rfl, helper_rational, fun n =>
    ⟨symmetric_power n, private_zero n, encoder_isometry n, excitation_isometry n,
      excitation_vacuum, encode_stinespring, half_erasure n,
      fun _ _ _ => half_erasure_amplify n⟩⟩

end CapacityPositivity.Helper
end
end

/- Positivity.Comparison -/
section
/-!
# From a positive block to a bounded comparison

The comparison uses only ensembles of ordinary quantum states. The
complementary term of the mixed channel is a second direct comparison
on the purification memory. Thus a binary test of a single mixed
channel needs at most twice the input times the old memory dimension.
-/

noncomputable section
namespace CapacityPositivity.Comparison
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open CapacityPositivity.Telescoping CapacityPositivity.Balanced Split

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

def gap (M : KrausChannel I O K) (N : KrausChannel I K O) (s : Signals (I × L)) : ℝ :=
  info (M.tensor (keep L)) s - info (N.tensor (keep L)) s

def Ordered (M : KrausChannel I O K) (N : KrausChannel I K O) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (s : Signals (I × L)), gap M N s ≤ 0

def Violation (M : KrausChannel I O K) (N : KrausChannel I K O) (d : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L), Fintype.card L ≤ d ∧
    ∃ s : Signals (I × L), 0 < gap M N s

theorem dual (M : KrausChannel I O K) (N : KrausChannel I K O) (s : Signals (I × L)) :
    difference (mix M N) s = (gap M N s + gap M N (masked s)) / 2 := by
  rw [difference_mix, gap, gap, masked_info, masked_info]
  ring

theorem nonpositive_mix (M : KrausChannel I O K) (N : KrausChannel I K O)
    (h : Ordered M N) : Nonpositive (mix M N) := by
  intro L _ _ s
  rw [dual]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos (h L s) (h _ _)) (by norm_num)

theorem extract (M : KrausChannel I O K) (N : KrausChannel I K O) (b : ℕ)
    (h : WitnessAt (mix M N) b 2) (hi : 0 < Fintype.card I) :
    Violation M N (2 * (Fintype.card I * b)) := by
  obtain ⟨L, fl, dl, hl, s, hs, hpos⟩ := h
  rw [dual] at hpos
  by_cases hp : 0 < gap M N s
  · refine ⟨L, fl, dl, hl.trans ?_, s, hp⟩
    exact (Nat.le_mul_of_pos_left b hi).trans (Nat.le_mul_of_pos_left _ (by decide))
  · refine ⟨Fin s.size × I × L, inferInstance, inferInstance, ?_, masked s, by linarith⟩
    simp only [Fintype.card_prod, Fintype.card_fin, hs]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)

section Physical
variable (M : KrausChannel I O K) (N : KrausChannel I K O)

/-- Reindexing and positive public dilution both preserve this implication. -/
def Reflects (T : Channel) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (s : Signals (Fin T.input × L)),
    0 < difference T.kraus s →
    ∃ u : Signals (I × L), u.size = s.size ∧ 0 < difference (mix M N) u

theorem ordered_zero (T : Channel) (hT : Reflects M N T) (h : Ordered M N) :
    (parallel T (Helper.asChannel Helper.helper)).P = 0 ∧
    (parallel T (Helper.asChannel Helper.helper)).Q = 0 := by
  refine parallel_zero _ _ ?_ (nonpositive_symmetric Helper.helper_symmetric)
  intro L _ _ s
  by_contra! hp
  obtain ⟨u, _, hu⟩ := hT L s hp
  exact hu.not_ge (nonpositive_mix M N h L u)

/-- With block index n there are n+1 uses. The dimension factor 2 comes
from the binary test. The extra reference from a full twirl is unnecessary. -/
theorem early_violation (T : Channel) (hT : Reflects M N T)
    (n d : ℕ) (hi : 0 < Fintype.card I) (hI : Fintype.card I ≤ d)
    (ho : T.output ≤ d) (hk : T.env ≤ d) (ha : 3 ≤ d)
    (hp : 0 < (parallel T (Helper.asChannel Helper.helper)).p n) :
    Violation M N (2 * d ^ (2 * (n+1))) := by
  have hw := parallel_binary_witness T (Helper.asChannel Helper.helper) n d ho hk ha ha
    (nonpositive_symmetric Helper.helper_symmetric) hp
  obtain ⟨L, fl, dl, hl, s, hs, hpos⟩ := hw
  obtain ⟨u, hu, hu'⟩ := hT L s hpos
  obtain ⟨F, ff, df, hf, r, hr⟩ := extract M N (d ^ (2*n+1))
    ⟨L, fl, dl, hl, u, hu.trans hs, hu'⟩ hi
  refine ⟨F, ff, df, hf.trans ?_, r, hr⟩
  rw [show 2 * (n+1) = 2*n+1+1 by omega, pow_succ' d (2*n+1), Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact Nat.mul_le_mul_right _ hI

end Physical
end CapacityPositivity.Comparison
end
end


