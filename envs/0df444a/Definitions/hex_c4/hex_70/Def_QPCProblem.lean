-- Prove2me | Definitions.hex_c4.hex_70.Def_QPCProblem
-- name    : QPCProblem
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:34:39.228511+00:00
-- url     : https://prove2.me/theorems/c470d7ce-4206-5a10-91f3-1ba86a8b6251
-- title:
--   Real rational Choi descriptions and capacity thresholds
-- statement:
--   A finite-dimensional channel is specified by its input and output dimensions and its exact real rational Choi entries. For a block of $n+1$ uses, $q_n$ and $p_n$ optimize coherent and private information per use in bits. Their suprema define $Q$ and $P$. The predicates here specify computable reductions, recognition, decidability and promises about the first finitely many blocks.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Noncomputability.ChannelModel, Noncomputability.Rational, Noncomputability.Problem, Positivity.Problem.

import Definitions.hex_ca.hex_a2.Def_ECBase02
import Mathlib.Computability.Halting
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Computability.Reduce

/- Noncomputability.ChannelModel -/
section
/-!
# Matrix channels and the four regularized rates

Section I of `noncomputability.tex`. Each block is a genuine Kraus tensor power.
An input can be any density matrix on the whole block. Even for private
information we retain all finite ensembles of mixed states. Entropies
inside the one-block optimization are in nats. The normalized rates are
in bits per use. As in the vendor model, index n denotes n+1 channel uses.
-/

noncomputable section

namespace Noncomputability

open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
open scoped ComplexOrder

/-- A concrete channel, with computational bases for every register. -/
structure Channel where
  input : ℕ
  output : ℕ
  env : ℕ
  input_pos : 0 < input
  output_pos : 0 < output
  kraus : KrausChannel (Fin input) (Fin output) (Fin env)

namespace Channel

def dim (T : Channel) : ℕ := max T.input T.output

/-- Unnormalized Choi matrix in input-output order. -/
def choi (T : Channel) :
    Matrix (Fin T.input × Fin T.output) (Fin T.input × Fin T.output) ℂ :=
  Matrix.of fun ia jb => T.kraus.map (Matrix.single ia.1 jb.1 1) ia.2 jb.2

def realRationalChoi (T : Channel) : Prop :=
  ∀ i j a b, ∃ q : ℚ, T.choi (i,a) (j,b) = (q : ℂ)

section Block

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ] [DecidableEq κ]

abbrev Signals (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Ensemble (Set.univ : Set (DensityMatrix ι))

variable (N : KrausChannel ι ο κ)

/-- Use the same probability law and input ensemble for both outputs. -/
def imageEnsemble (e : Signals ι) : Ensemble N.outputs where
  size := e.size
  weight := e.weight
  weight_nonneg := e.weight_nonneg
  weight_sum := e.weight_sum
  state i := N.output (e.state i)
  state_mem i := ⟨e.state i, rfl⟩

omit [DecidableEq κ] in
def coherent (ρ : DensityMatrix ι) : ℝ :=
  (N.output ρ).vonNeumann - (N.complementary.output ρ).vonNeumann

def privateDifference (e : Signals ι) : ℝ :=
  (imageEnsemble N e).information - (imageEnsemble N.complementary e).information

def quantumInfo : ℝ := sSup (Set.range (coherent N))

def privateInfo : ℝ := sSup (Set.range (privateDifference N))

end Block

variable (T : Channel)

/-- All four quantities use the identical Kraus tensor power and inputs on
the whole tensor product. No restriction is placed on entanglement. -/
def q (n : ℕ) : ℝ :=
  quantumInfo (positiveTensorPower T.kraus n) / Real.log 2 / (↑(n+1 : ℕ) : ℝ)

def p (n : ℕ) : ℝ :=
  privateInfo (positiveTensorPower T.kraus n) / Real.log 2 / (↑(n+1 : ℕ) : ℝ)

def c (n : ℕ) : ℝ := normalizedPowerHolevo T.kraus n

def h (n : ℕ) : ℝ :=
  (positiveTensorPower T.kraus n).minimumEntropy / Real.log 2 / (↑(n+1 : ℕ) : ℝ)

def Q : ℝ := sSup (Set.range T.q)
def P : ℝ := sSup (Set.range T.p)
def C : ℝ := sSup (Set.range T.c)
def hInf : ℝ := sInf (Set.range T.h)

end Channel
end Noncomputability
end
end

/- Noncomputability.Rational -/
section
/-!
# Rational outputs of partial recursive algorithms

A triple of naturals represents a signed fraction. We prove computability
of the comparisons used in Section VII by arithmetic on the codes. There
is no oracle for comparison, approximation or exact arithmetic on reals.
-/
namespace Noncomputability

abbrev Fraction := ℕ × ℕ × ℕ

namespace Fraction

def rat (q : Fraction) : ℚ := ((q.1 : ℚ) - q.2.1) / (q.2.2 + 1 : ℚ)

noncomputable def val (q : Fraction) : ℝ := (q.rat : ℝ)

theorem val_eq (q : Fraction) :
    q.val = ((q.1 : ℝ) - q.2.1) / (q.2.2 + 1 : ℝ) := by
  simp [val, rat]

theorem rat_surjective : Function.Surjective rat := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hd := q.den_pos
  have he : ((q.num.toNat : ℤ) - (-q.num).toNat) = q.num := by omega
  have he' : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by exact_mod_cast he
  change ((q.num.toNat : ℚ) - (-q.num).toNat) / (↑(q.den - 1) + 1 : ℚ) = q
  rw [he', ← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel hd, Rat.num_div_den]

def flip (x : Fraction) : Fraction := (x.2.1, x.1, x.2.2)
def scale (n : ℕ) (x : Fraction) : Fraction := (n * x.1, n * x.2.1, x.2.2)
def plus (x y : Fraction) : Fraction :=
  (x.1 * (y.2.2+1) + y.1 * (x.2.2+1), x.2.1 * (y.2.2+1) + y.2.1 * (x.2.2+1),
    x.2.2 * (y.2.2+1) + y.2.2)

theorem val_flip (x : Fraction) : x.flip.val = - x.val := by
  simp only [val_eq, flip]
  ring

theorem val_scale (n : ℕ) (x : Fraction) : (scale n x).val = n * x.val := by
  simp only [val_eq, scale, Nat.cast_mul]
  ring

theorem val_plus (x y : Fraction) : (plus x y).val = x.val + y.val := by
  simp only [val_eq, plus, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  field_simp
  ring

theorem val_lt (x y : Fraction) :
    x.val < y.val ↔ x.1 * (y.2.2+1) + y.2.1 * (x.2.2+1) <
      y.1 * (x.2.2+1) + x.2.1 * (y.2.2+1) := by
  rw [val_eq, val_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h
  · rify
    linarith
  · rify at h
    linarith

section
open Primrec

theorem flip_rec : Primrec flip :=
  ((fst.comp snd).pair (fst.pair (snd.comp snd)))

theorem scale_rec : Primrec₂ scale :=
  (nat_mul.comp fst (fst.comp snd)).pair
    ((nat_mul.comp fst (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))

private theorem num : Primrec (fun x : Fraction => x.1) := fst
private theorem negNum : Primrec (fun x : Fraction => x.2.1) := fst.comp snd
private theorem den : Primrec (fun x : Fraction => x.2.2 + 1) := succ.comp (snd.comp snd)

theorem plus_rec : Primrec₂ plus :=
  (nat_add.comp (nat_mul.comp (num.comp fst) (den.comp snd))
    (nat_mul.comp (num.comp snd) (den.comp fst))).pair
  ((nat_add.comp (nat_mul.comp (negNum.comp fst) (den.comp snd))
    (nat_mul.comp (negNum.comp snd) (den.comp fst))).pair
  (nat_add.comp (nat_mul.comp ((snd.comp snd).comp fst) (den.comp snd))
    ((snd.comp snd).comp snd)))

theorem lt_rec : PrimrecRel (fun x y : Fraction => x.val < y.val) := by
  have h : PrimrecPred (fun p : Fraction × Fraction =>
      p.1.1 * (p.2.2.2+1) + p.2.2.1 * (p.1.2.2+1) <
      p.2.1 * (p.1.2.2+1) + p.1.2.1 * (p.2.2.2+1)) :=
    nat_lt.comp
      (nat_add.comp (nat_mul.comp (num.comp fst) (den.comp snd))
        (nat_mul.comp (negNum.comp snd) (den.comp fst)))
      (nat_add.comp (nat_mul.comp (num.comp snd) (den.comp fst))
        (nat_mul.comp (negNum.comp fst) (den.comp snd)))
  exact h.of_eq fun p => (val_lt p.1 p.2).symm

end
end Fraction

/-- An exact rational-valued function with a computable output code. -/
def Named {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ g : α → Fraction, Computable g ∧ ∀ x, (g x).val = f x

namespace Named

variable {α β : Type} [Primcodable α] [Primcodable β] {f g : α → ℝ}

theorem comp (hf : Named f) {i : β → α} (hi : Computable i) :
    Named (fun x => f (i x)) := by
  obtain ⟨u, hu, eu⟩ := hf
  exact ⟨_, hu.comp hi, fun x => eu _⟩

theorem nat {n : α → ℕ} (hn : Computable n) : Named (fun x => (n x : ℝ)) :=
  ⟨_, hn.pair (Computable.const (0, 0)), fun x => by simp [Fraction.val_eq]⟩

theorem const (n : ℕ) : Named (fun _ : α => (n : ℝ)) := nat (Computable.const n)

theorem add (hf : Named f) (hg : Named g) : Named (fun x => f x + g x) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, Fraction.plus_rec.to_comp.comp hu hv,
    fun x => by simp [Fraction.val_plus, eu, ev]⟩

theorem neg (hf : Named f) : Named (fun x => -f x) := by
  obtain ⟨u, hu, eu⟩ := hf
  exact ⟨_, Fraction.flip_rec.to_comp.comp hu, fun x => by simp [Fraction.val_flip, eu]⟩

theorem sub (hf : Named f) (hg : Named g) : Named (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem scale {n : α → ℕ} (hn : Computable n) (hf : Named f) :
    Named (fun x => (n x : ℝ) * f x) := by
  obtain ⟨u, hu, eu⟩ := hf
  exact ⟨_, Fraction.scale_rec.to_comp.comp hn hu,
    fun x => by simp [Fraction.val_scale, eu]⟩

theorem lt (hf : Named f) (hg : Named g) : ComputablePred (fun x => f x < g x) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  classical
  have h := Fraction.lt_rec.decide.to_comp.comp hu hv
  exact h.computablePred.of_eq (fun x => by rw [eu, ev])

end Named

/-- A uniform algorithm for absolute error at most one. Only this much
effectivity will be needed of the baseline and the error function. -/
def UnitApprox {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ g, Named g ∧ ∀ x, |g x - f x| ≤ 1

/-- Standard effective real-valued function, with positive precision index. -/
def Effective {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ g : α × ℕ → ℝ, Named g ∧ ∀ x n, |g (x, n) - f x| ≤ 1 / ((n : ℝ) + 1)

theorem Effective.unitApprox {α : Type} [Primcodable α] {f : α → ℝ}
    (h : Effective f) : UnitApprox f := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp (Computable.id.pair (Computable.const 0)),
    fun x => by simpa using e x 0⟩

end Noncomputability
end

/- Noncomputability.Problem -/
section
/-!
# The computational problem of Theorem 1

The input is the matrix, with the two dimensions. Its description contains
no environmental dimension, dilation, tensor power, or optimal ensemble.
A program may diverge on inputs outside its promise.
-/
noncomputable section
namespace Noncomputability

/-- The four nested lists are indexed by i, a, j, b (input-output order). -/
abbrev MatrixCode := ℕ × ℕ × List (List (List (List Fraction)))

def MatrixCode.dim (s : MatrixCode) := max s.1 s.2.1

theorem MatrixCode.dim_computable : Computable MatrixCode.dim :=
  (Primrec.nat_max.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp

/-- Every entry must be exact and every list must have the correct length. -/
def Encodes (s : MatrixCode) (T : Channel) : Prop :=
  ∃ a : Fin T.input → Fin T.output → Fin T.input → Fin T.output → Fraction,
    s = (T.input, T.output, List.ofFn fun i => List.ofFn fun x =>
      List.ofFn fun j => List.ofFn fun y => a i x j y) ∧
    ∀ i x j y, T.choi (i,x) (j,y) = ((a i x j y).rat : ℂ)

theorem Encodes.dim {s : MatrixCode} {T : Channel} (h : Encodes s T) :
    s.dim = T.dim := by
  obtain ⟨_, rfl, _⟩ := h
  rfl

theorem realRationalChoi_iff (T : Channel) :
    T.realRationalChoi ↔ ∃ s, Encodes s T := by
  classical
  constructor
  · intro h
    have hex (i x j y) : ∃ q : Fraction, T.choi (i,x) (j,y) = (q.rat : ℂ) := by
      obtain ⟨r, hr⟩ := h i j x y
      obtain ⟨q, rfl⟩ := Fraction.rat_surjective r
      exact ⟨q, hr⟩
    choose a ha using hex
    exact ⟨_, a, rfl, ha⟩
  · rintro ⟨_, a, _, ha⟩ i j x y
    exact ⟨_, ha i x j y⟩

end Noncomputability
end
end

/- Positivity.Problem -/
section
/-!
# Decision problems for positive capacity

A program sees only the two dimensions and the rational Choi table.
Its behavior on malformed or unpromised inputs is unrestricted. Each
reduction outputs a valid description on *every* input. Rates are in bits
per use and block index n denotes n + 1 uses.
-/

namespace CapacityPositivity
open Noncomputability
open Nat.Partrec (Code)

/-- A restriction may refer to the exact code, for instance through a cutoff rule. -/
abbrev Promise := MatrixCode → Channel → Prop

def unrestricted : Promise := fun _ _ => True

/-- Recognizability on descriptions satisfying the promise. -/
def RecognizableOn (D : Promise) (A : Channel → Prop) : Prop :=
  ∃ yes : MatrixCode → Prop, REPred yes ∧
    ∀ s T, Encodes s T → D s T → (yes s ↔ A T)

/-- A decider is allowed to diverge outside its promised domain. -/
def DecidableOn (D : Promise) (A : Channel → Prop) : Prop :=
  ∃ f : MatrixCode →. Bool, Partrec f ∧
    ∀ s T, Encodes s T → D s T → ∃ b, b ∈ f s ∧ (b = true ↔ A T)

/-- Every c.e. subset of the naturals has a total many-one reduction
whose range consists entirely of valid promised inputs. -/
def HardOn (D : Promise) (A : Channel → Prop) : Prop :=
  ∀ p : ℕ → Prop, REPred p → ∃ g : ℕ → MatrixCode, Computable g ∧
    ∀ i, ∃ T, Encodes (g i) T ∧ D (g i) T ∧ (p i ↔ A T)

def CompleteOn (D : Promise) (A : Channel → Prop) : Prop :=
  RecognizableOn D A ∧ HardOn D A

/-- Both tests must work on the very same computable output table. -/
def JointReduction (r : ℝ) (D : Promise) : Prop :=
  ∃ g : Code → MatrixCode, Computable g ∧
    ∀ c, ∃ T, Encodes (g c) T ∧ D (g c) T ∧
      ((c.eval 0).Dom → r < T.Q ∧ T.Q ≤ T.P) ∧
      (¬(c.eval 0).Dom → T.P = r ∧ T.Q = r)

def Cutoff (ℓ : MatrixCode → ℕ) : Prop :=
  Computable ℓ ∧ ∀ s, 0 < ℓ s

def plateau (ℓ : MatrixCode → ℕ) (r ε : ℝ) : Promise :=
  fun s T => T.P ≤ r + ε ∧ ∀ n, n + 1 ≤ ℓ s → T.q n = r ∧ T.p n = r

/-- The exact two alternatives in the promise problem of Theorem 6. -/
def dichotomy (ℓ : MatrixCode → ℕ) (r ε : ℝ) : Promise :=
  fun s T => plateau ℓ r ε s T ∧ ((T.Q = r ∧ T.P = r) ∨ (r < T.Q ∧ T.Q ≤ T.P))

def Classification (r : ℝ) (D : Promise) : Prop :=
  CompleteOn D (fun T => r < T.Q) ∧ CompleteOn D (fun T => r < T.P) ∧
  ¬DecidableOn D (fun T => r < T.Q) ∧ ¬DecidableOn D (fun T => r < T.P)

/-- Theorem 1 of positivity.tex. -/
def PositivityStatement : Prop :=
  JointReduction 0 unrestricted ∧ Classification 0 unrestricted

/-- Corollary 5 of positivity.tex. -/
def DelayStatement : Prop :=
  ∀ ℓ, Cutoff ℓ → ∀ ε : ℚ, 0 < ε →
    JointReduction 0 (plateau ℓ 0 ε) ∧
    ¬DecidableOn (plateau ℓ 0 ε) (fun T => 0 < T.Q) ∧
    ¬DecidableOn (plateau ℓ 0 ε) (fun T => 0 < T.P)

/-- Theorem 6 of positivity.tex. -/
def ThresholdStatement : Prop :=
  ∀ r : ℚ, 0 ≤ r → Classification r unrestricted ∧
    ∀ ℓ, Cutoff ℓ → ∀ ε : ℚ, 0 < ε →
      ¬DecidableOn (dichotomy ℓ r ε) (fun T => (r : ℝ) < T.Q)

end CapacityPositivity
end


