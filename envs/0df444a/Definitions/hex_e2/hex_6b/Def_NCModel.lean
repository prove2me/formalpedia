-- Prove2me | Definitions.hex_e2.hex_6b.Def_NCModel
-- name    : NCModel
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:53:23.175984+00:00
-- url     : https://prove2.me/theorems/e26b6856-3f0f-5969-b0fe-96b1b725d974
-- title:
--   Computable descriptions, permutation tests and channel rates
-- statement:
--   The input specifies both dimensions and every entry of a real rational Choi matrix. An estimator must terminate on every valid description satisfying its promise, and the error is evaluated at the greater dimension.
--
--   A permutation test measures how often a list of signed words fixes a common point. Its value is the supremum of the scores over finite actions. The reduction uses a computable family of tests with value one precisely on halting inputs, a family of channels simulating their scores in minimum output entropy, and a sharing construction that relates entropy to capacity. These are separate existence statements.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.Problem, Noncomputability.PowerModel, Noncomputability.Search, Noncomputability.TransferModel.

import Definitions.hex_c4.hex_70.Def_QPCProblem
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Noncomputability.Problem -/
section
noncomputable section
namespace Noncomputability
/-- The quantifier over programs precedes the channel and all its descriptions. -/
def Estimable (F : Channel → ℝ) (e : ℕ → ℝ) (promise : Channel → Prop) : Prop :=
  ∃ p : MatrixCode →. Fraction, Partrec p ∧
    ∀ s T, Encodes s T → promise T →
      ∃ q ∈ p s, |q.val - F T| ≤ e T.dim

def AllChannels (_ : Channel) : Prop := True

def CloseRates (δ : ℝ) (T : Channel) : Prop :=
  ∀ n, T.c n - T.q n ≤ δ

/-- Natural and binary logarithms differ by a positive constant in the
little-o classes used here. The rates themselves are in bits. -/
def logScale (d : ℕ) : ℝ := Real.log d
def sqrtLogScale (d : ℕ) : ℝ := Real.sqrt (Real.log d)

/-- Restriction of a partial estimator to any computably generated family
of valid, promised inputs is a total computable rational-valued function. -/
theorem Estimable.restrict {α : Type} [Primcodable α] {F : Channel → ℝ}
    {e : ℕ → ℝ} {P : Channel → Prop} (h : Estimable F e P)
    (T : α → Channel) (s : α → MatrixCode) (hs : Computable s)
    (enc : ∀ i, Encodes (s i) (T i)) (promise : ∀ i, P (T i)) :
    ∃ x, Named x ∧ ∀ i, |x i - F (T i)| ≤ e (T i).dim := by
  obtain ⟨p, hp, h⟩ := h
  choose q hq eq using fun i => h (s i) _ (enc i) (promise i)
  exact ⟨_, ⟨q, (hp.comp hs).of_eq_tot hq, fun i => rfl⟩, eq⟩

end Noncomputability
end
end

/- Noncomputability.PowerModel -/
section
/-! # Tensor powers in lexicographic coordinates -/

namespace Noncomputability.Channel
open Nonadditivity RegularizedHolevo

/-- Lexicographic radix-d encoding of the r+1 copies of a basis.
The newest coordinate is the least significant digit. -/
def flatten (d : ℕ) : (r : ℕ) → PositiveTensorIndex (Fin d) r ≃ Fin (d^(r+1))
  | 0 => finCongr (pow_one d).symm
  | r+1 => (((flatten d r).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv).trans
      (finCongr (pow_succ d (r+1)).symm)

@[simp] theorem flatten_zero (d : ℕ) (i : Fin d) :
    (flatten d 0 i).val = i.val := rfl

@[simp] theorem flatten_succ (d r : ℕ) (x : PositiveTensorIndex (Fin d) r) (i : Fin d) :
    (flatten d (r+1) (x,i)).val = i.val + d * (flatten d r x).val := rfl

noncomputable section

variable (T : Channel)

/-- A channel whose single use is r+1 parallel uses of T. -/
def power (r : ℕ) : Channel where
  input := T.input^(r+1)
  output := T.output^(r+1)
  env := T.env^(r+1)
  input_pos := pow_pos T.input_pos _
  output_pos := pow_pos T.output_pos _
  kraus := ((positiveTensorPower T.kraus r).reindex (flatten _ r) (flatten _ r)).reindexKraus
    (flatten _ r)

theorem power_dim (r : ℕ) : (T.power r).dim = T.dim^(r+1) := by
  unfold dim power
  dsimp
  rcases le_total T.input T.output with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h _)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h _)]

end
end Noncomputability.Channel
end

/- Noncomputability.Search -/
section
/-!
# The search in Section VII

The stage of an entropy construction need not give a uniform separation.
Dovetailing over witnesses avoids any computable lower bound on the gap or
computable threshold for the converse. These theorems use the halting
predicate of Mathlib, evaluated on the fixed input zero.
-/

namespace Noncomputability
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable

/-- Machine and construction stage. -/
abbrev Stage := Code × ℕ

theorem search_re {α : Type} [Primcodable α] {p : α × ℕ → Prop}
    (hp : ComputablePred p) : REPred fun a => ∃ j, p (a,j) := by
  obtain ⟨d, h⟩ := hp
  have hf : Partrec (fun a => Nat.rfind fun j => Part.some (decide (p (a,j)))) :=
    Partrec.rfind h.partrec
  refine hf.dom_re.of_eq fun a => ?_
  refine (@Nat.rfind_dom (fun j => Part.some (decide (p (a,j))))).trans ?_
  simp

/-- Existential search with no totality requirement on the individual checks. -/
theorem dovetail_re {α : Type} [Primcodable α] {p : α × ℕ → Prop}
    (hp : REPred p) : REPred fun a => ∃ j, p (a,j) := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  have he (i : α × ℕ) : (c.eval (encode i)).Dom ↔ p i := by
    rw [hc]
    simp [Part.dom_iff_mem, Part.mem_assert_iff]
  let probe (z : α × ℕ) :=
    evaln (Nat.unpair z.2).2 c (encode (z.1, (Nat.unpair z.2).1))
  have ht : Computable probe :=
    primrec_evaln.to_comp.comp
      (((Computable.snd.comp (Computable.unpair.comp Computable.snd)).pair
        (Computable.const c)).pair
        (Computable.encode.comp (Computable.fst.pair
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)))))
  have hh : REPred (fun a => ∃ j, (probe (a,j)).isSome = true) :=
    search_re (ComputablePred.computable_iff.mpr
      ⟨_, Primrec.option_isSome.to_comp.comp ht, rfl⟩)
  refine hh.of_eq fun a => ?_
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hj
    exact ⟨(Nat.unpair j).1, (he _).mp (Part.dom_iff_mem.mpr ⟨x, evaln_sound hx⟩)⟩
  · rintro ⟨k,hk⟩
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp ((he _).mpr hk)
    obtain ⟨t,ht'⟩ := evaln_complete.mp hx
    exact ⟨Nat.pair k t, Option.isSome_iff_exists.mpr ⟨x, by
      simpa only [probe, Nat.unpair_pair, Option.mem_def] using ht'⟩⟩

/-- A sound criterion at every stage and a witness at some stage for
each nonhalting machine cannot be recursively enumerable. -/
theorem not_re_of_halting_separation (p : Code × ℕ → Prop)
    (sound : ∀ c : Code, (c.eval 0).Dom → ∀ k, ¬p (c,k))
    (complete : ∀ c : Code, ¬(c.eval 0).Dom → ∃ k, p (c,k)) :
    ¬REPred p := by
  intro hp
  apply ComputablePred.halting_problem_not_re 0
  refine (dovetail_re hp).of_eq fun c => ⟨?_, complete c⟩
  rintro ⟨k,hk⟩ h
  exact sound c h k hk

/-- A possibly different positive repetition count is available at every stage. -/
abbrev Trial := Stage × ℕ

def copies (t : Trial) : ℕ := t.2 + 1

theorem copies_computable : Computable copies := Computable.succ.comp Computable.snd

theorem copies_pos (t : Trial) : (0 : ℝ) < copies t := by
  unfold copies
  positivity

/-- Even signals with computable, varying error bars cannot display this
separation profile. We only need one useful repetition per stage, with no
algorithm for finding that repetition. -/
theorem no_separating_observations (D : Stage → ℝ)
    (yes : ∀ c : Code, (c.eval 0).Dom → ∀ k, D (c,k) ≤ 0)
    (no : ∀ c : Code, ¬(c.eval 0).Dom → ∀ B : ℝ, ∃ k, B < D (c,k))
    (x e : Trial → ℝ) (hx : Named x) (he : Named e)
    (bound : ∀ t, |x t - copies t * D t.1| ≤ e t)
    (K : ℝ) (small : ∀ i : Stage, ∃ r : ℕ, e (i,r) ≤ copies (i,r) * K) :
    False := by
  apply not_re_of_halting_separation (fun i => ∃ r, e (i,r) < x (i,r)) _ _
    (dovetail_re (he.lt hx).to_re)
  · intro c hc k
    rintro ⟨r,h⟩
    have h₁ := (abs_le.mp (bound ((c,k),r))).2
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (copies_pos ((c,k),r)).le (yes c hc k)
    exact h.not_ge (by dsimp at h₁; linarith)
  · intro c hc
    obtain ⟨k,hk⟩ := no c hc (2*K)
    obtain ⟨r,hr⟩ := small (c,k)
    refine ⟨k,r,?_⟩
    have h₁ := (abs_le.mp (bound ((c,k),r))).1
    have h₂ := mul_lt_mul_of_pos_left hk (copies_pos ((c,k),r))
    dsimp at h₁
    linarith

end Noncomputability
end

/- Noncomputability.TransferModel -/
section
/-!
# Finite-block hypotheses of the sharing construction

For each machine and scale, apply the construction to r+1 copies of N.
We require a program producing actual Choi matrices and integer offsets.
The dimension constant may depend on the entire base channel.
-/

namespace Noncomputability
open Nonadditivity

/-- A uniform description of a family by exact rational Choi matrices. -/
def Described {α : Type} [Primcodable α] (N : α → Channel) : Prop :=
  ∃ s : α → MatrixCode, Computable s ∧ ∀ i, Encodes (s i) (N i)

/-- The two endpoint estimates and size bound of Section II. The width
test here uses log of the output dimension as a sufficient entropy bound. -/
def HasSharing (N : Stage → Channel) (δ : ℝ) : Prop :=
  ∃ (M : Trial → Channel) (a : Trial → ℕ) (L : Trial → ℝ),
    Described M ∧ Computable a ∧ (∀ t, 1 ≤ L t) ∧
    (∀ t, Scalar.log2 ((N t.1).power t.2).output + 1 ≤ δ * L t) ∧
    (∀ t n, (a t : ℝ) - ((N t.1).power t.2).h n ≤ (M t).q n) ∧
    (∀ t n, (M t).c n ≤ (a t : ℝ) - ((N t.1).power t.2).h n +
      (((N t.1).power t.2).h n + 1) / L t) ∧
    (∀ i : Stage, ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ,
      logScale (M (i,r)).dim ≤ (K * ((r : ℝ) + 1)) ^ 2)

end Noncomputability
end

/- Noncomputability.TestModel -/
section
/-!
# Finite permutation tests (Section III)

The block index `n` always means a nonempty set of `n+1` sites. Products below
use `Equiv.trans` so letters act in their order of appearance in a word.
-/

namespace Noncomputability

/-- A finite set of generators and a list of words tested at one common
uniform site. A true sign bit selects the inverse of a generator. -/
structure PermutationTest where
  generators : ℕ
  queries : ℕ
  words : Fin queries → List (Fin generators × Bool)
  table : (Fin queries → Bool) → ℚ
  table_nonneg : ∀ b, 0 ≤ table b
  table_le_one : ∀ b, table b ≤ 1

namespace PermutationTest

abbrev Site (n : ℕ) := Fin (n + 1)
abbrev Perm (n : ℕ) := Equiv.Perm (Site n)
abbrev Letter (T : PermutationTest) := Fin T.generators × Bool
abbrev Action (T : PermutationTest) (n : ℕ) := Fin T.generators → Perm n

variable (T : PermutationTest) {n : ℕ}

def letterPerm (σ : T.Action n) (a : T.Letter) : Perm n :=
  if a.2 then (σ a.1).symm else σ a.1

def run (σ : T.Action n) : List T.Letter → Perm n
  | [] => Equiv.refl _
  | a :: w => (T.letterPerm σ a).trans (run σ w)

def representatives (σ : T.Action n) (i : Fin T.queries) : Perm n :=
  T.run σ (T.words i)

/-- All fixed-point bits are evaluated at the same site. -/
def bits (π : Fin T.queries → Perm n) (v : Site n) (i : Fin T.queries) : Bool :=
  decide (π i v = v)

/-- The exact acceptance probability for any choice of representatives. -/
def scoreRat (π : Fin T.queries → Perm n) : ℚ :=
  (∑ v : Site n, T.table (T.bits π v)) / (n + 1 : ℚ)

/-- A finite rational maximization, including when no generators or questions occur. -/
def blockScoreRat (n : ℕ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : T.Action n ↦ T.scoreRat (T.representatives σ)

noncomputable section

def score (π : Fin T.queries → Perm n) : ℝ :=
  (∑ v : Site n, (T.table (T.bits π v) : ℝ)) / (n + 1 : ℝ)

def acceptance (σ : T.Action n) : ℝ := T.score (T.representatives σ)

def blockScore (n : ℕ) : ℝ := ⨆ σ : T.Action n, T.acceptance σ

def value : ℝ := ⨆ n : ℕ, T.blockScore n

/-- Normalized Hamming distance on permutations of the block. -/
def dist (p q : Perm n) : ℝ :=
  (∑ v : Site n, if p v = q v then (0 : ℝ) else 1) / (n + 1 : ℝ)

/-- Lists of the designated short cycles, with one orientation and starting
point chosen for each directed cycle. Their weights are defined below. -/
structure Relations (V : Type) where
  pairs : Finset (V × V)
  triples : Finset (V × V × V)

namespace Relations

variable {V : Type} (R : Relations V)

/-- The two length-two checks tying an occurrence to its symbol. -/
def Linked (x a : V) : Prop :=
  ∃ h, (x, h) ∈ R.pairs ∧ (h, a) ∈ R.pairs

/-- A two-cycle on fresh occurrences checks the inverse relation. -/
def Inverse (a b : V) : Prop :=
  ∃ x y, R.Linked x a ∧ R.Linked y b ∧ (x, y) ∈ R.pairs

/-- A three-cycle checks the product via an inverse symbol. -/
def Product (a b c : V) : Prop :=
  ∃ x y z d, R.Linked x a ∧ R.Linked y b ∧ R.Linked z d ∧
    (x, y, z) ∈ R.triples ∧ R.Inverse c d

/-- A derivation that a symbol represents a nonempty word in the given
generators. Intermediate symbols may be shared between derivations. -/
inductive Represents (g : Fin T.generators → V) : List T.Letter → V → Prop
  | positive (i : Fin T.generators) : Represents g [(i, false)] (g i)
  | negative (i : Fin T.generators) (b : V) (h : R.Inverse (g i) b) :
    Represents g [(i, true)] b
  | product {u w : List T.Letter} {a b c : V}
    (hu : Represents g u a) (hw : Represents g w b) (h : R.Product a b c) :
    Represents g (u ++ w) c

/-- Empty words always return the trivial permutation. -/
def Covers (g : Fin T.generators → V) (reps : Fin T.queries → Option V) : Prop :=
  ∀ i, match reps i with
    | none => T.words i = []
    | some v => R.Represents T g (T.words i) v

def read (σ : V → Perm n) (a : Option V) : Perm n :=
  match a with
  | none => Equiv.refl _
  | some v => σ v

def D₂ (σ : V → Perm n) : ℝ :=
  ∑ e ∈ R.pairs, dist ((σ e.1).trans (σ e.2)) (Equiv.refl _)

def D₃ (σ : V → Perm n) : ℝ :=
  ∑ e ∈ R.triples, dist (((σ e.1).trans (σ e.2.1)).trans (σ e.2.2)) (Equiv.refl _)

def defect (σ : V → Perm n) : ℝ := R.D₂ σ + R.D₃ σ

def Includes (R S : Relations V) : Prop := S.pairs ⊆ R.pairs ∧ S.triples ⊆ R.triples

def merge [DecidableEq V] (R S : Relations V) : Relations V :=
  ⟨R.pairs ∪ S.pairs, R.triples ∪ S.triples⟩

def Holds (R : Relations V) (σ : V → Perm n) : Prop :=
  (∀ p ∈ R.pairs, (σ p.1).trans (σ p.2) = Equiv.refl _) ∧
    (∀ p ∈ R.triples, ((σ p.1).trans (σ p.2.1)).trans (σ p.2.2) = Equiv.refl _)

end Relations

/-! ### Generating a finite witness for every test

We name vertices in an ambient alphabet of finite words. Only the finitely
many names in the lists of checks, the representatives and the generators
are used. Products are parenthesized from the right. This amounts to using
suffixes instead of prefixes, without reversing traversal order.
-/

namespace Canonical

abbrev Word (T : PermutationTest) := List T.Letter
abbrev Symbol (T : PermutationTest) := Word T × Bool

/-- Additional names carry a gate key, the represented symbol, a slot number,
and a flag distinguishing a helper from its occurrence. -/
inductive Vertex (T : PermutationTest) where
  | symbol (name : Symbol T)
  | occurrence (key : Word T) (a : Symbol T) (slot : Fin 5) (helper : Bool)
  deriving DecidableEq

abbrev Network (T : PermutationTest) := Relations (Vertex T)

variable {T}

def base (a : Symbol T) : Vertex T := .symbol a
def occ (key : Word T) (a : Symbol T) (j : Fin 5) : Vertex T := .occurrence key a j false
def aux (key : Word T) (a : Symbol T) (j : Fin 5) : Vertex T := .occurrence key a j true

def inverseChecks (key : Word T) (a b : Symbol T) : Network T :=
  ⟨{(occ key a 0, occ key b 1),
    (occ key a 0, aux key a 0), (aux key a 0, base a),
    (occ key b 1, aux key b 1), (aux key b 1, base b)}, ∅⟩

def tripleChecks (key : Word T) (a b c : Symbol T) : Network T :=
  ⟨{(occ key a 2, aux key a 2), (aux key a 2, base a),
    (occ key b 3, aux key b 3), (aux key b 3, base b),
    (occ key c 4, aux key c 4), (aux key c 4, base c)},
    {(occ key a 2, occ key b 3, occ key c 4)}⟩

def productChecks (u w : Word T) : Network T :=
  let k := u ++ w
  (tripleChecks k (u, false) (w, false) (k, true)).merge
    (inverseChecks k (k, false) (k, true))

def letterChecks (a : T.Letter) : Network T :=
  if a.2 then inverseChecks [a] ([(a.1, false)], false) ([a], false) else ⟨∅, ∅⟩

def checks : Word T → Network T
  | [] => ⟨∅, ∅⟩
  | [a] => letterChecks a
  | a :: b :: w => (letterChecks a).merge
    ((checks (b :: w)).merge (productChecks [a] (b :: w)))

def network (T : PermutationTest) : Network T :=
  ⟨Finset.univ.biUnion fun i ↦ (checks (T.words i)).pairs,
    Finset.univ.biUnion fun i ↦ (checks (T.words i)).triples⟩

def generator (T : PermutationTest) (i : Fin T.generators) : Vertex T :=
  base ([(i, false)], false)

def representatives (T : PermutationTest) (i : Fin T.queries) : Option (Vertex T) :=
  if T.words i = [] then none else some (base (T.words i, false))

def evalSymbol (σ : T.Action n) (a : Symbol T) : Perm n :=
  if a.2 then (T.run σ a.1).symm else T.run σ a.1

def lift (σ : T.Action n) : Vertex T → Perm n
  | .symbol a => evalSymbol σ a
  | .occurrence _ a _ false => evalSymbol σ a
  | .occurrence _ a _ true => (evalSymbol σ a).symm

end Canonical

end
end PermutationTest
end Noncomputability
end

/- Noncomputability.LossModel -/
section
/-!
# Per-use entropy accounting for (20)

Write x for ℓ. Then p = 1/x, b = 2x^40, z = x⁻¹⁰, τ = 2x⁹.
L and the number of mismatched indices have both been divided by
the number of uses. The constant K may depend on the finite test.
The four signed losses are measured relative to their baseline terms.
-/

noncomputable section
namespace Noncomputability
open Nonadditivity Entropy Channels RegularizedHolevo

structure Losses where
  excess : ℝ
  mismatches : ℝ
  cycles : ℝ
  missed : ℝ
  deletion : ℝ
  arrows : ℝ
  equality : ℝ
  rejection : ℝ
  excess_nonneg : 0 ≤ excess
  mismatches_nonneg : 0 ≤ mismatches
  cycles_nonneg : 0 ≤ cycles
  missed_nonneg : 0 ≤ missed

/-- D is the fixed denominator 5 · 2^60 · k² of the type penalty.
The cycle term uses z² ≥ z³. The rejection loss is already multiplied by τ.
The constant in each line includes all bounded terms per use. -/
structure Losses.Bounds (w : Losses) (x K D : ℝ) : Prop where
  deletion : w.deletion ≤ K / x * w.excess - x^32 / D * w.mismatches + K
  arrows : w.arrows ≤ K / x^6 * w.excess + K * x^30 * w.mismatches -
    2 * x^10 / 4 * w.cycles + K
  equality : w.equality ≤ K / x^28 * w.excess + K * x^10 * w.mismatches -
    2 * x^10 / 12 * w.missed + K
  rejection : w.rejection ≤ K / x^29 * w.excess +
    K * x^9 * (w.cycles + w.missed) + K

def tau (x : ℝ) : ℝ := 2 * x^9

abbrev Channel.BlockInput (N : Channel) (n : ℕ) :=
  PositiveTensorIndex (Fin N.input) n

/-- Entropy in bits per use, on an arbitrary joint state. -/
def Channel.bits (N : Channel) (n : ℕ) (ρ : DensityMatrix (N.BlockInput n)) : ℝ :=
  ((positiveTensorPower N.kraus n).output ρ).vonNeumann / Real.log 2 / ((n+1 : ℕ) : ℝ)

/-- The Bell construction must supply an actual input, at every length. -/
def BellUpper (N : Channel) (T : PermutationTest) (x U : ℝ) :=
  ∀ n, ∃ ρ, N.bits n ρ ≤ U + tau x * (1 - T.blockScore n)

/-- The same K and D must work at every length and for every pure
vector of the whole block. Only the witnesses w may depend on the input. -/
def PureAccounting (N : Channel) (T : PermutationTest) (x U K D : ℝ) : Prop :=
  ∀ n (v : N.BlockInput n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
    ∃ w : Losses, w.Bounds x K D ∧
      U + tau x * (1 - T.blockScore n) + w.excess -
        w.deletion - w.arrows - w.equality - w.rejection - K ≤ N.bits n (pureState v hv)

end Noncomputability
end
end

/- Noncomputability.ConstructionModel -/
section
/-!
# Three construction problems sufficient for Theorem 1

All program inputs, including acceptance tables, have finite descriptions.
These are propositions, so a theorem using them takes the construction
proofs as explicit arguments. No declarations here assert their existence.
-/
namespace Noncomputability
open Nat.Partrec Filter

/-- Generator count, words in signed generators, and the acceptance table
in binary order with bit zero the least significant bit. -/
abbrev TestCode := ℕ × List (List (ℕ × Bool)) × List Fraction

def EncodesTest (s : TestCode) (T : PermutationTest) : Prop :=
  s.1 = T.generators ∧
  s.2.1 = (List.ofFn fun i => (T.words i).map fun a => (a.1.val,a.2)) ∧
  ∃ q : Fin (2 ^ T.queries) → Fraction, s.2.2 = List.ofFn q ∧
    ∀ i, (q i).rat = T.table (fun j => i.val.testBit j.val)

def DescribedTests (T : Code → PermutationTest) : Prop :=
  ∃ s : Code → TestCode, Computable s ∧ ∀ c, EncodesTest (s c) (T c)

/-- Section III. No uniform promise gap appears. -/
def HardTests : Prop :=
  ∃ T : Code → PermutationTest, DescribedTests T ∧ ∀ c, (c.eval 0).Dom ↔ (T c).value = 1

/-- Sections IV–VII. The program generating the channel descriptions
must be total even when the input machine never halts. -/
def EntropyConstruction : Prop :=
  ∀ T : Code → PermutationTest, DescribedTests T →
    ∃ (N : Stage → Channel) (U x : Stage → ℝ),
      Described N ∧ UnitApprox U ∧ (∀ i, 1 ≤ x i) ∧
      (∀ c, Tendsto (fun k => x (c,k)) atTop atTop) ∧
      (∀ i, BellUpper (N i) (T i.1) (x i) (U i)) ∧
      (∀ c, ∃ K D : ℝ, 0 ≤ K ∧ 0 < D ∧ ∀ᶠ k in atTop,
        PureAccounting (N (c,k)) (T c) (x (c,k)) (U (c,k)) K D)

/-- Section II. The construction produces rational matrix descriptions
uniformly over all stages and all repetition counts. -/
def SharingConstruction : Prop :=
  ∀ N : Stage → Channel, Described N → ∀ δ : ℚ, 0 < δ → HasSharing N δ

end Noncomputability
end

/- Noncomputability.PermutationTest -/
section
/-!
# Sharp finite permutation scores and short-relation stability

We prove the maximum is a finite rational optimization, establish a
uniform version of equation (1) and construct exact extensions to all
the designated relations.
-/

namespace Noncomputability
namespace PermutationTest
noncomputable section

variable (T : PermutationTest) {n : ℕ}

theorem score_eq_cast (π : Fin T.queries → Perm n) :
    T.score π = (T.scoreRat π : ℝ) := by
  simp [score, scoreRat, Rat.cast_sum]

theorem score_nonneg (π : Fin T.queries → Perm n) : 0 ≤ T.score π := by
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity)
  exact Rat.cast_nonneg.mpr (T.table_nonneg _)

theorem score_le_one (π : Fin T.queries → Perm n) : T.score π ≤ 1 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  calc
    _ ≤ ∑ _ : Site n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact_mod_cast T.table_le_one (T.bits π i)
    _ = _ := by simp [Site]

theorem acceptance_le_blockScore (σ : T.Action n) :
    T.acceptance σ ≤ T.blockScore n := by
  refine le_ciSup (f := fun σ : T.Action n ↦ T.acceptance σ) ?_ σ
  exact ⟨1, by rintro _ ⟨τ, rfl⟩; exact T.score_le_one _⟩

theorem exists_optimal (n : ℕ) : ∃ σ : T.Action n, T.acceptance σ = T.blockScore n :=
  exists_eq_ciSup_of_finite

theorem blockScore_eq_cast (n : ℕ) : T.blockScore n = (T.blockScoreRat n : ℝ) := by
  obtain ⟨σ, hσ⟩ := T.exists_optimal n
  apply le_antisymm
  · rw [← hσ, acceptance, score_eq_cast, Rat.cast_le]
    exact Finset.le_sup' (f := fun τ : T.Action n ↦ T.scoreRat (T.representatives τ))
      (Finset.mem_univ σ)
  · have h : T.blockScoreRat n ≤ T.scoreRat (T.representatives σ) := by
      apply Finset.sup'_le
      intro τ _
      have hτ := (T.acceptance_le_blockScore τ).trans_eq hσ.symm
      rwa [acceptance, acceptance, score_eq_cast, score_eq_cast, Rat.cast_le] at hτ
    rw [← hσ, acceptance, score_eq_cast, Rat.cast_le]
    exact h

theorem blockScore_nonneg (n : ℕ) : 0 ≤ T.blockScore n :=
  (T.score_nonneg _).trans (T.acceptance_le_blockScore (n := n) fun _ ↦ Equiv.refl _)

theorem blockScore_le_one (n : ℕ) : T.blockScore n ≤ 1 :=
  ciSup_le fun _ ↦ T.score_le_one _

theorem blockScore_le_value (n : ℕ) : T.blockScore n ≤ T.value := by
  refine le_ciSup (f := T.blockScore) ?_ n
  exact ⟨1, by rintro _ ⟨m, rfl⟩; exact T.blockScore_le_one m⟩

theorem value_le_one : T.value ≤ 1 := ciSup_le T.blockScore_le_one

theorem value_nonneg : 0 ≤ T.value :=
  (T.blockScore_nonneg 0).trans (T.blockScore_le_value 0)

theorem dist_nonneg (p q : Perm n) : 0 ≤ dist p q := by
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity)
  split <;> norm_num

@[simp] theorem dist_self (p : Perm n) : dist p p = 0 := by simp [dist]

theorem dist_symm (p q : Perm n) : dist p q = dist q p := by
  simp only [dist, eq_comm (a := p _)]

theorem dist_triangle (p q r : Perm n) : dist p r ≤ dist p q + dist q r := by
  unfold dist
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  by_cases h : p i = q i
  · simp [h]
  by_cases g : q i = r i
  · simp [← g, h]
  simp only [if_neg h, if_neg g]
  split <;> norm_num

theorem dist_pre (p q r : Perm n) : dist (r.trans p) (r.trans q) = dist p q := by
  unfold dist
  rw [← Equiv.sum_comp r (fun i ↦ if p i = q i then (0 : ℝ) else 1)]
  rfl

theorem dist_post (p q r : Perm n) : dist (p.trans r) (q.trans r) = dist p q := by
  simp [dist, r.injective.eq_iff]

theorem dist_trans (p q r s : Perm n) :
    dist (p.trans q) (r.trans s) ≤ dist p r + dist q s := by
  simpa only [dist_post, dist_pre] using
    dist_triangle (p.trans q) (r.trans q) (r.trans s)

private theorem table_disagreement (π ρ : Fin T.queries → Perm n) (v : Site n) :
    (T.table (T.bits π v) : ℝ) ≤ (T.table (T.bits ρ v) : ℝ) +
      ∑ i, if π i v = ρ i v then (0 : ℝ) else 1 := by
  have h0 : 0 ≤ (T.table (T.bits ρ v) : ℝ) := Rat.cast_nonneg.mpr (T.table_nonneg _)
  have h1 : (T.table (T.bits π v) : ℝ) ≤ 1 := by exact_mod_cast T.table_le_one _
  have nonneg (i : Fin T.queries) (_ : i ∈ Finset.univ) :
      0 ≤ (if π i v = ρ i v then (0 : ℝ) else 1) := by split <;> norm_num
  by_cases h : ∀ i, π i v = ρ i v
  · have eq : T.bits π v = T.bits ρ v := by ext i; simp [bits, h]
    rw [eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg nonneg)
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine h1.trans (le_add_of_nonneg_of_le h0 ?_)
  simpa only [if_neg hi] using Finset.single_le_sum nonneg (Finset.mem_univ i)

/-- No regularity of the acceptance table is needed. Changing one or more
bits at a point can increase its contribution by at most one. -/
theorem score_le (π ρ : Fin T.queries → Perm n) :
    T.score π ≤ T.score ρ + ∑ i, dist (π i) (ρ i) := by
  unfold score dist
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i v ↦ if π i v = ρ i v then (0 : ℝ) else 1), ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun v _ ↦ T.table_disagreement π ρ v) (by positivity)

namespace Relations

variable {V : Type} (R : Relations V)

variable (σ : V → Perm n)

theorem D₂_nonneg : 0 ≤ R.D₂ σ :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg _ _

theorem D₃_nonneg : 0 ≤ R.D₃ σ :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg _ _

theorem defect_nonneg : 0 ≤ R.defect σ := add_nonneg (R.D₂_nonneg σ) (R.D₃_nonneg σ)

theorem pair_le {x y : V} (h : (x, y) ∈ R.pairs) :
    dist ((σ x).trans (σ y)) (Equiv.refl _) ≤ R.defect σ := by
  refine le_add_of_le_of_nonneg ?_ (R.D₃_nonneg σ)
  exact Finset.single_le_sum (f := fun e : V × V ↦ dist ((σ e.1).trans (σ e.2)) (Equiv.refl _))
    (fun _ _ ↦ dist_nonneg _ _) h

theorem triple_le {x y z : V} (h : (x, y, z) ∈ R.triples) :
    dist (((σ x).trans (σ y)).trans (σ z)) (Equiv.refl _) ≤ R.defect σ := by
  refine le_add_of_nonneg_of_le (R.D₂_nonneg σ) ?_
  exact Finset.single_le_sum (f := fun e : V × V × V ↦
    dist (((σ e.1).trans (σ e.2.1)).trans (σ e.2.2)) (Equiv.refl _))
    (fun _ _ ↦ dist_nonneg _ _) h

theorem linked_le {x a : V} (h : R.Linked x a) :
    dist (σ x) (σ a) ≤ 2 * R.defect σ := by
  obtain ⟨y, h₁, h₂⟩ := h
  have l := R.pair_le σ h₁
  have r := R.pair_le σ h₂
  have a₁ : dist (σ x) (σ y).symm ≤ R.defect σ := by
    rw [← dist_post _ _ (σ y), Equiv.symm_trans_self]
    exact l
  have a₂ : dist (σ a) (σ y).symm ≤ R.defect σ := by
    rw [← dist_pre _ _ (σ y), Equiv.self_trans_symm]
    exact r
  rw [dist_symm] at a₂
  linarith [dist_triangle (σ x) (σ y).symm (σ a)]

theorem inverse_le {a b : V} (h : R.Inverse a b) :
    dist ((σ a).trans (σ b)) (Equiv.refl _) ≤ 5 * R.defect σ := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  rw [dist_symm]
  refine (dist_triangle _ ((σ x).trans (σ y)) _).trans ?_
  rw [dist_symm (Equiv.refl _)]
  linarith [R.pair_le σ hxy, R.linked_le σ hx, R.linked_le σ hy,
    dist_trans (σ x) (σ y) (σ a) (σ b)]

theorem product_le {a b c : V} (h : R.Product a b c) :
    dist (σ c) ((σ a).trans (σ b)) ≤ 12 * R.defect σ := by
  obtain ⟨x, y, z, d, hx, hy, hz, hxyz, hd⟩ := h
  rw [← dist_post _ _ (σ d)]
  refine (dist_triangle _ (Equiv.refl _) _).trans ?_
  have h₁ := R.triple_le σ hxyz
  rw [dist_symm] at h₁
  linarith [h₁, R.inverse_le σ hd, R.linked_le σ hx, R.linked_le σ hy, R.linked_le σ hz,
    dist_triangle (Equiv.refl _) (((σ x).trans (σ y)).trans (σ z))
      (((σ a).trans (σ b)).trans (σ d)),
    dist_trans (σ x) (σ y) (σ a) (σ b),
    dist_trans ((σ x).trans (σ y)) (σ z) ((σ a).trans (σ b)) (σ d)]

theorem run_append (τ : T.Action n) (u w : List T.Letter) :
    T.run τ (u ++ w) = (T.run τ u).trans (T.run τ w) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, run, ih, run]; rfl

/-- Each leaf costs at most five defects and each binary multiplication
adds at most twelve. Keeping the subtraction of twelve is important
in the induction step. -/
theorem represents_le {g : Fin T.generators → V} {w : List T.Letter} {a : V}
    (h : R.Represents T g w a) :
    dist (σ a) (T.run (σ ∘ g) w) ≤ (17 * (w.length : ℝ) - 12) * R.defect σ := by
  induction h with
  | positive i =>
    change dist (σ (g i)) (σ (g i)) ≤ _
    rw [dist_self]
    simp only [List.length_singleton, Nat.cast_one]
    linarith [R.defect_nonneg σ]
  | negative i b h =>
    change dist (σ b) (σ (g i)).symm ≤ _
    rw [← dist_pre _ _ (σ (g i)), Equiv.self_trans_symm]
    simp only [List.length_singleton, Nat.cast_one]
    linarith [R.inverse_le σ h]
  | @product u w a b c _ _ h hu hw =>
    rw [run_append, List.length_append, Nat.cast_add]
    refine (dist_triangle _ ((σ a).trans (σ b)) _).trans ?_
    linarith [R.product_le σ h,
      dist_trans (σ a) (σ b) (T.run (σ ∘ g) u) (T.run (σ ∘ g) w)]

theorem read_le {g : Fin T.generators → V} {reps : Fin T.queries → Option V}
    (h : R.Covers T g reps) (i : Fin T.queries) :
    dist (read σ (reps i)) (T.representatives (σ ∘ g) i) ≤
      17 * ((T.words i).length : ℝ) * R.defect σ := by
  have hi := h i
  unfold representatives
  cases he : reps i with
  | none =>
    rw [he] at hi
    change T.words i = [] at hi
    simp [hi, read, run]
  | some a =>
    rw [he] at hi
    change R.Represents T g (T.words i) a at hi
    change dist (σ a) _ ≤ _
    exact (R.represents_le T σ hi).trans
      (mul_le_mul_of_nonneg_right (by linarith) (R.defect_nonneg σ))

/-- Equation (1) with an explicit constant independent of the number
of sites, the assignment and all choices of witnesses for the checks. -/
theorem score_le_blockScore {g : Fin T.generators → V} {reps : Fin T.queries → Option V}
    (h : R.Covers T g reps) :
    T.score (read σ ∘ reps) ≤ T.blockScore n +
      (∑ i, 17 * ((T.words i).length : ℝ)) * (R.D₂ σ + R.D₃ σ) := by
  apply (T.score_le _ (T.representatives (σ ∘ g))).trans
  rw [Finset.sum_mul]
  exact add_le_add (T.acceptance_le_blockScore _)
    (Finset.sum_le_sum fun i _ ↦ R.read_le T σ h i)
end Relations

/-- Cyclically rotating a product does not change its normalized defect. -/
theorem dist_rotate (p q : Perm n) :
    dist (p.trans q) (Equiv.refl _) = dist (q.trans p) (Equiv.refl _) := by
  rw [← dist_post _ _ p, ← dist_pre (q.trans p) (Equiv.refl _) p]
  rfl

namespace Relations

variable {V : Type}

theorem Includes.split [DecidableEq V] {R S U : Relations V} (h : R.Includes (S.merge U)) :
    R.Includes S ∧ R.Includes U := by
  exact ⟨⟨Finset.subset_union_left.trans h.1, Finset.subset_union_left.trans h.2⟩,
    ⟨Finset.subset_union_right.trans h.1, Finset.subset_union_right.trans h.2⟩⟩

theorem Holds.merge [DecidableEq V] {R S : Relations V} {σ : V → Perm n}
    (h : R.Holds σ) (k : S.Holds σ) : (R.merge S).Holds σ := by
  constructor
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (h.1 p) (k.1 p)
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (h.2 p) (k.2 p)

theorem Holds.zero {R : Relations V} {σ : V → Perm n} (h : R.Holds σ) :
    R.D₂ σ = 0 ∧ R.D₃ σ = 0 := by
  constructor
  · exact Finset.sum_eq_zero fun p hp ↦ by rw [h.1 p hp, dist_self]
  · exact Finset.sum_eq_zero fun p hp ↦ by rw [h.2 p hp, dist_self]

end Relations

namespace Canonical

variable {T}

variable {R : Network T}

theorem checkedInverse {key : Word T} {a b : Symbol T}
    (h : R.Includes (inverseChecks key a b)) : R.Inverse (base a) (base b) := by
  refine ⟨occ key a 0, occ key b 1, ⟨aux key a 0, ?_, ?_⟩, ⟨aux key b 1, ?_, ?_⟩, ?_⟩
  all_goals apply h.1; simp [inverseChecks]

theorem checkedProduct {u w : Word T} (h : R.Includes (productChecks u w)) :
    R.Product (base (u, false)) (base (w, false)) (base (u ++ w, false)) := by
  obtain ⟨ht, hi⟩ := h.split
  let k := u ++ w
  refine ⟨occ k (u, false) 2, occ k (w, false) 3, occ k (k, true) 4, base (k, true),
    ⟨aux k (u, false) 2, ?_, ?_⟩, ⟨aux k (w, false) 3, ?_, ?_⟩,
    ⟨aux k (k, true) 4, ?_, ?_⟩, ht.2 (by simp [tripleChecks, k]), checkedInverse hi⟩
  all_goals apply ht.1; simp [tripleChecks, k]

theorem checkedLetter {a : T.Letter} (h : R.Includes (letterChecks a)) :
    R.Represents T (generator T) [a] (base ([a], false)) := by
  rcases a with ⟨i, _ | _⟩
  · exact .positive i
  · exact .negative i _ (checkedInverse (key := [(i, true)]) h)

theorem checkedWord (a : T.Letter) (w : Word T) (h : R.Includes (checks (a :: w))) :
    R.Represents T (generator T) (a :: w) (base (a :: w, false)) := by
  induction w generalizing a with
  | nil => exact checkedLetter h
  | cons b w ih =>
    rw [checks] at h
    obtain ⟨ha, hu⟩ := h.split
    obtain ⟨hw, hm⟩ := hu.split
    exact .product (checkedLetter ha) (ih b hw) (checkedProduct hm)

theorem covers (T : PermutationTest) :
    (network T).Covers T (generator T) (representatives T) := by
  intro i
  have h : (network T).Includes (checks (T.words i)) :=
    ⟨fun _ he ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩,
      fun _ he ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩
  unfold representatives
  cases hw : T.words i with
  | nil => simp
  | cons a w =>
    rw [hw] at h
    simpa using checkedWord a w h

variable (σ : T.Action n)

theorem inverseHolds (key : Word T) (a b : Symbol T)
    (h : (evalSymbol σ a).trans (evalSymbol σ b) = Equiv.refl _) :
    (inverseChecks key a b).Holds (lift σ) := by
  simp [Relations.Holds, inverseChecks, base, occ, aux, lift, h]

theorem tripleHolds (key : Word T) (a b c : Symbol T)
    (h : ((evalSymbol σ a).trans (evalSymbol σ b)).trans (evalSymbol σ c) = Equiv.refl _) :
    (tripleChecks key a b c).Holds (lift σ) := by
  simp [Relations.Holds, tripleChecks, base, occ, aux, lift, h]

theorem productHolds (u w : Word T) : (productChecks u w).Holds (lift σ) := by
  apply Relations.Holds.merge
  · apply tripleHolds
    simp only [evalSymbol, Relations.run_append]
    exact Equiv.self_trans_symm _
  · apply inverseHolds
    simp [evalSymbol]

theorem letterHolds (a : T.Letter) : (letterChecks a).Holds (lift σ) := by
  rcases a with ⟨i, _ | _⟩
  · simp [letterChecks, Relations.Holds]
  · simp only [letterChecks, if_true]
    apply inverseHolds
    change (σ i).trans (σ i).symm = Equiv.refl _
    exact Equiv.self_trans_symm _

theorem wordHolds (w : Word T) : (checks w).Holds (lift σ) := by
  induction w with
  | nil => simp [checks, Relations.Holds]
  | cons a w ih =>
    cases w with
    | nil => exact letterHolds σ a
    | cons b w =>
      rw [checks]
      exact (letterHolds σ a).merge (ih.merge (productHolds σ [a] (b :: w)))

theorem lift_holds : (network T).Holds (lift σ) := by
  constructor
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact (wordHolds σ (T.words i)).1 p hi
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact (wordHolds σ (T.words i)).2 p hi

theorem lift_representatives :
    Relations.read (lift σ) ∘ representatives T = T.representatives σ := by
  ext i x
  simp only [Function.comp_apply, representatives, PermutationTest.representatives]
  cases T.words i with
  | nil => simp [Relations.read, run]
  | cons a w => simp [Relations.read, base, lift, evalSymbol]

/-- Zero-defect extension of any finite action, at the same number of sites. -/
theorem lift_exact :
    (network T).D₂ (lift σ) = 0 ∧ (network T).D₃ (lift σ) = 0 ∧
    T.score (Relations.read (lift σ) ∘ representatives T) = T.acceptance σ := by
  obtain ⟨h, k⟩ := (lift_holds σ).zero
  exact ⟨h, k, by rw [lift_representatives]; rfl⟩

/-- Robust bound for the generated network. The assignment is completely
unconstrained and need not arise from generator permutations. -/
theorem sound (T : PermutationTest) (τ : Vertex T → Perm n) :
    T.score (Relations.read τ ∘ representatives T) ≤ T.blockScore n +
      (∑ i, 17 * ((T.words i).length : ℝ)) * ((network T).D₂ τ + (network T).D₃ τ) :=
  Relations.score_le_blockScore T (network T) τ (covers T)

/-- A zero-defect assignment attains the largest genuine test score. -/
theorem optimal_lift (T : PermutationTest) (n : ℕ) :
    ∃ τ : Vertex T → Perm n, (network T).D₂ τ = 0 ∧ (network T).D₃ τ = 0 ∧
      T.score (Relations.read τ ∘ representatives T) = T.blockScore n := by
  obtain ⟨ρ, hρ⟩ := T.exists_optimal n
  obtain ⟨h, k, l⟩ := lift_exact ρ
  exact ⟨lift ρ, h, k, l.trans hρ⟩

end Canonical

end
end PermutationTest
end Noncomputability
end


