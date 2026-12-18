-- Prove2me | Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
-- name    : UnionShapley_Core
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:55.795491+00:00
-- url     : https://prove2.me/theorems/a6b03cad-4e60-5702-a2f3-232d94317e2c
-- title:
--   Finite games, player and group values, extensions, axioms, semivalues, and Shapley group values
-- statement:
--   This definition package formalizes normalized transferable-utility games, Harsanyi dividends, player and group values, sum/merge/sequential extensions, all player and group axioms used in the paper, (consistent) player semivalues, group weak consistent semivalues, Marichal's generalized semivalues, synergy semivalues, and the Shapley, Union Shapley, Merge Shapley, sum-Shapley and Intersection Shapley values.
--
--   Players are natural numbers: one infinite universe containing every finite player set N : Finset ℕ. A game is a characteristic function on finite coalitions with v(∅)=0, used on subsets of N. Player and group values are bundled with locality: they depend on v only through its restriction to N, so they are exactly functions of the paper's games (N, v). Symmetry quantifies over bijections of N (permutations of ℕ mapping N onto N). The merged player [S] is the fresh player N.sup id + 1 outside N. A sequential order is an injective rank function on the assessed coalition. Semivalue weights are nonnegative (Weber's characterization, p. 5) and normalized by ∑_{t=1}^{n} C(n−1,t−1)β(t)=1, correcting the printed C(n, t−1).
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, definitions and axioms, pp. 3–16 (PDF 3–16)

import Mathlib

open scoped BigOperators

namespace UnionShapley

/-! Players are drawn from one fixed infinite universe, the natural numbers; a game
`(N, v)` is an active finite player set `N : Finset ℕ` together with a characteristic
function `v`.  The paper's `v : 2^N → ℝ` is read off on subsets of `N`; player and
group values are *local*: they see the game only through its restriction to `N`
(bundled in `PlayerValue` / `GroupValue`).  One universe of players is what lets
Null Player Out tie together the values on different player sets, as in the paper. -/

/-- A normalized characteristic function on finite coalitions of players. -/
structure Game where
  worth : Finset ℕ → ℝ
  empty_worth : worth ∅ = 0

instance : CoeFun Game (fun _ => Finset ℕ → ℝ) := ⟨Game.worth⟩

def zeroGame : Game := ⟨fun _ => 0, rfl⟩

def addGame (v w : Game) : Game :=
  ⟨fun T => v T + w T, by simp [v.empty_worth, w.empty_worth]⟩

def smulGame (c : ℝ) (v : Game) : Game :=
  ⟨fun T => c * v T, by simp [v.empty_worth]⟩

/-- The game `(M, v)`: values are read after intersecting with `M`. -/
def restrictGame (M : Finset ℕ) (v : Game) : Game :=
  ⟨fun T => v (T ∩ M), by simp [v.empty_worth]⟩

theorem restrictGame_restrictGame (M : Finset ℕ) (v : Game) :
    restrictGame M (restrictGame M v) = restrictGame M v := by
  cases v
  simp [restrictGame, Finset.inter_assoc]

/-- The unanimity game `u_A`.  The empty generator is assigned the zero game;
all uses in the paper have `A` nonempty. -/
def unanimity (A : Finset ℕ) : Game :=
  ⟨fun T => if A.Nonempty ∧ A ⊆ T then 1 else 0,
    by simp [Finset.nonempty_iff_ne_empty]⟩

/-- Harsanyi's dividend, with the alternating Möbius formula. -/
noncomputable def dividend (v : Game) (T : Finset ℕ) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U

/-- `(N, v)` is positive: all dividends of coalitions of `N` are nonnegative. -/
def IsPositive (N : Finset ℕ) (v : Game) : Prop :=
  ∀ T ⊆ N, 0 ≤ dividend v T

def IsNullPlayer (N : Finset ℕ) (v : Game) (i : ℕ) : Prop :=
  i ∈ N ∧ ∀ T ⊆ N.erase i, v (insert i T) = v T

def IsDummyPlayer (N : Finset ℕ) (v : Game) (i : ℕ) : Prop :=
  i ∈ N ∧ ∀ T ⊆ N.erase i, v (insert i T) = v T + v {i}

/-- A (player) value: a real number for every game `(N, v)` and player `i`,
depending on `v` only through its restriction to `N`. -/
structure PlayerValue where
  toFun : Finset ℕ → Game → ℕ → ℝ
  is_local : ∀ N v i, toFun N v i = toFun N (restrictGame N v) i

instance : CoeFun PlayerValue (fun _ => Finset ℕ → Game → ℕ → ℝ) := ⟨PlayerValue.toFun⟩

/-- A group value: a real number for every game `(N, v)` and coalition `S`
(only nonempty `S ⊆ N` are ever used), depending on `v` only through its
restriction to `N`. -/
structure GroupValue where
  toFun : Finset ℕ → Game → Finset ℕ → ℝ
  is_local : ∀ N v S, toFun N v S = toFun N (restrictGame N v) S

instance : CoeFun GroupValue (fun _ => Finset ℕ → Game → Finset ℕ → ℝ) := ⟨GroupValue.toFun⟩

/-- The player value given by evaluating a formula on the game restricted to `N`. -/
def PlayerValue.ofFormula (f : Finset ℕ → Game → ℕ → ℝ) : PlayerValue :=
  ⟨fun N v i => f N (restrictGame N v) i, fun N v i => by
    simp only [restrictGame_restrictGame]⟩

/-- The group value given by evaluating a formula on the game restricted to `N`. -/
def GroupValue.ofFormula (f : Finset ℕ → Game → Finset ℕ → ℝ) : GroupValue :=
  ⟨fun N v S => f N (restrictGame N v) S, fun N v S => by
    simp only [restrictGame_restrictGame]⟩

/-- The paper's convention `φ_∅(N, v) = 0` used in group Balanced Contributions. -/
def groupEval (φ : GroupValue) (N : Finset ℕ) (v : Game) (S : Finset ℕ) : ℝ :=
  if S.Nonempty then φ N v S else 0

def PlayerBalancedContributions (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N → i ≠ j →
    ψ N v i - ψ (N.erase j) (restrictGame (N.erase j) v) i =
      ψ N v j - ψ (N.erase i) (restrictGame (N.erase i) v) j

def PlayerNullOut (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i j : ℕ), IsNullPlayer N v j → i ∈ N.erase j →
    ψ N v i = ψ (N.erase j) (restrictGame (N.erase j) v) i

def PlayerDummy (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), IsDummyPlayer N v i → ψ N v i = v {i}

def PlayerMonotone (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), i ∈ N →
    (∀ A B, A ⊆ B → B ⊆ N → v A ≤ v B) → 0 ≤ ψ N v i

/-- Semivalue, eq. (1) on p. 5: for every (nonempty) player set `N` there are weights
`β`, normalized by `∑_{t=1}^{n} C(n-1, t-1) β(t) = 1`, with
`ψ_i = ∑_{T ∋ i} β(|T|) (v(T) - v(T \ {i}))`.  The weights are nonnegative
(Weber's characterization through Monotonicity, p. 5, used in the proof of Lemma 23,
p. 23); the printed `C(n, t-1)` is corrected to `C(n-1, t-1)`, under which the
Shapley and Banzhaf values are semivalues as the paper states. -/
def IsPlayerSemivalue (ψ : PlayerValue) : Prop :=
  ∀ N : Finset ℕ, N.Nonempty →
    ∃ β : ℕ → ℝ,
      (∀ t, 1 ≤ t → t ≤ N.card → 0 ≤ β t) ∧
      (∑ t ∈ Finset.Icc 1 N.card, ((N.card - 1).choose (t - 1) : ℝ) * β t) = 1 ∧
      ∀ (v : Game) (i : ℕ), i ∈ N →
        ψ N v i = ∑ T ∈ N.powerset.filter (fun T => i ∈ T),
          β T.card * (v T - v (T.erase i))

def IsConsistentSemivalue (ψ : PlayerValue) : Prop :=
  IsPlayerSemivalue ψ ∧ PlayerNullOut ψ

def PlayerDividendRepresentation (ψ : PlayerValue) (p : ℕ → ℝ) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), i ∈ N →
    ψ N v i = ∑ T ∈ N.powerset.filter (fun T => i ∈ T), p T.card * dividend v T

/-- An injective rank function encodes a permutation of the assessed coalition. -/
def IsOrderOn (S : Finset ℕ) (rank : ℕ → ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, rank i = rank j → i = j

def predecessors (S : Finset ℕ) (rank : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  S.filter (fun j => rank j < rank i)

def IsSumExtension (φ : GroupValue) (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    φ N v S = ∑ i ∈ S, ψ N v i

/-- The name of the merged player `[S]` in a game on `N`: a fresh player outside `N`. -/
def mergedPlayer (N : Finset ℕ) : ℕ :=
  N.sup id + 1

/-- The player set `N \ S ∪ {[S]}` of the merged game. -/
def mergeCarrier (N S : Finset ℕ) : Finset ℕ :=
  insert (mergedPlayer N) (N \ S)

/-- `T \ {[S]} ∪ S` if `[S] ∈ T`, and `T` otherwise. -/
def unmergeCoalition (N S T : Finset ℕ) : Finset ℕ :=
  if mergedPlayer N ∈ T then T.erase (mergedPlayer N) ∪ S else T

/-- The merged game `v_[S]` of p. 5 (defined for every coalition `S ⊆ N`). -/
def mergedGame (N S : Finset ℕ) (v : Game) : Game :=
  ⟨fun T => v (unmergeCoalition N S T), by simp [unmergeCoalition, v.empty_worth]⟩

def IsMergeExtension (φ : GroupValue) (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    φ N v S = ψ (mergeCarrier N S) (mergedGame N S v) (mergedPlayer N)

def IsSequentialExtension (φ : GroupValue) (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    ∀ rank : ℕ → ℕ, IsOrderOn S rank →
      φ N v S = ∑ i ∈ S,
        ψ (N \ predecessors S rank i) (restrictGame (N \ predecessors S rank i) v) i

def ExtendsPlayerValue (φ : GroupValue) (ψ : PlayerValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), i ∈ N → φ N v {i} = ψ N v i

/-- Potential (p. 8): `f : G → ℝ` with `f(∅, v) = 0`; `f` is evaluated on games
`(N, v)`, i.e. on `v` restricted to `N`. -/
def IsPotential (φ : GroupValue) : Prop :=
  ∃ f : Finset ℕ → Game → ℝ,
    (∀ v : Game, f ∅ v = 0) ∧
    ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      φ N v S = f N (restrictGame N v) - f (N \ S) (restrictGame (N \ S) v)

def GroupBalancedContributions (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S T : Finset ℕ), S ⊆ N → T ⊆ N →
    groupEval φ N v S - groupEval φ (N \ T) (restrictGame (N \ T) v) (S \ T) =
      groupEval φ N v T - groupEval φ (N \ S) (restrictGame (N \ S) v) (T \ S)

def SingletonEfficiency (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game), ∑ i ∈ N, φ N v {i} = v N

/-- The game `u^φ(Q) = ∑_{i ∈ Q} φ_{i}(Q, v)` of Proposition 5. -/
def derivedSingletonGame (φ : GroupValue) (v : Game) : Game :=
  ⟨fun Q => ∑ i ∈ Q, φ Q (restrictGame Q v) {i}, by simp⟩

/-- The game `π(v)` with `π(v)(π(T)) = v(T)`. -/
def permGame (π : Equiv.Perm ℕ) (v : Game) : Game :=
  ⟨fun T => v (T.map π.symm.toEmbedding), by simp [v.empty_worth]⟩

def GroupLinearity (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v w : Game) (c : ℝ) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    φ N (addGame v w) S = φ N v S + φ N w S ∧
    φ N (smulGame c v) S = c * φ N v S

/-- Symmetry (p. 10) for every bijection `π : N → N` (a permutation of the
universe mapping `N` onto itself). -/
def GroupSymmetry (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (π : Equiv.Perm ℕ), N.map π.toEmbedding = N →
    ∀ S : Finset ℕ, S ⊆ N → S.Nonempty →
      φ N v S = φ N (permGame π v) (S.map π.toEmbedding)

def GroupNullPlayer (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), IsNullPlayer N v i →
    φ N v {i} = 0 ∧
    ∀ S : Finset ℕ, S ⊆ N.erase i → S.Nonempty → φ N v (insert i S) = φ N v S

def GroupDummyPlayer (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), IsDummyPlayer N v i →
    φ N v {i} = v {i} ∧
    ∀ S : Finset ℕ, S ⊆ N.erase i → S.Nonempty → φ N v (insert i S) = φ N v S + v {i}

def DummifyingPlayer (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ), IsDummyPlayer N v i →
    φ N v {i} = v {i} ∧
    ∀ S : Finset ℕ, S ⊆ N.erase i → S.Nonempty → φ N v (insert i S) = 0

def WeakMonotonicity (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    IsPositive N v → 0 ≤ φ N v S

def GroupNullOut (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (i : ℕ) (S : Finset ℕ), IsNullPlayer N v i →
    S ⊆ N.erase i → S.Nonempty →
      φ N v S = φ (N.erase i) (restrictGame (N.erase i) v) S

/-- `φ_S = ∑_{T ⊆ N, S ∩ T ≠ ∅} p^{|S∩T|}_{|T|} Δ_v(T)`; `p t q` stands for `p^q_t`. -/
def RepresentsGroupWeights (φ : GroupValue) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    φ N v S = ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty),
      p T.card (S ∩ T).card * dividend v T

def AdmissibleWeights (p : ℕ → ℕ → ℝ) : Prop :=
  p 1 1 = 1 ∧ ∀ t q, 1 ≤ q → q ≤ t → 0 ≤ p t q

def IsGroupWeakConsistentSemivalue (φ : GroupValue) : Prop :=
  ∃ p : ℕ → ℕ → ℝ, AdmissibleWeights p ∧ RepresentsGroupWeights φ p

/-- `φ_S = ∑_{S ⊆ T ⊆ N} p^{|S|}_{|T|} Δ_v(T)`. -/
def RepresentsSynergyWeights (φ : GroupValue) (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
    φ N v S = ∑ T ∈ N.powerset.filter (fun T => S ⊆ T),
      p T.card S.card * dividend v T

def IsSynergySemivalue (φ : GroupValue) : Prop :=
  ∃ p : ℕ → ℕ → ℝ, AdmissibleWeights p ∧ RepresentsSynergyWeights φ p

/-- The Shapley value, `SV_i(N, v) = ∑_{T ⊆ N, i ∈ T} Δ_v(T)/|T|` (p. 4). -/
noncomputable def shapleyValue : PlayerValue :=
  PlayerValue.ofFormula fun N v i =>
    ∑ T ∈ N.powerset.filter (fun T => i ∈ T), dividend v T / T.card

/-- The Union Shapley value, eq. (2). -/
noncomputable def unionShapley : GroupValue :=
  GroupValue.ofFormula fun N v S =>
    ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), dividend v T / T.card

/-- The Intersection Shapley value (p. 15). -/
noncomputable def intersectionShapley : GroupValue :=
  GroupValue.ofFormula fun N v S =>
    ∑ T ∈ N.powerset.filter (fun T => S ⊆ T), dividend v T / T.card

/-- The sum extension of the Shapley value. -/
noncomputable def sumShapley : GroupValue :=
  GroupValue.ofFormula fun N v S => ∑ i ∈ S, shapleyValue N v i

noncomputable def scaledIntersectionShapley : GroupValue :=
  GroupValue.ofFormula fun N v S => S.card * intersectionShapley N v S

/-- The Merge Shapley value `MS_S(N, v) = SV_[S](N \ S ∪ {[S]}, v_[S])` (p. 5). -/
noncomputable def mergeShapley : GroupValue :=
  GroupValue.ofFormula fun N v S =>
    shapleyValue (mergeCarrier N S) (mergedGame N S v) (mergedPlayer N)

def GroupEquality (φ : GroupValue) : Prop :=
  ∀ N : Finset ℕ, N.Nonempty →
    ∀ S T : Finset ℕ, S ⊆ N → T ⊆ N → S.Nonempty → T.Nonempty →
      φ N (unanimity N) S = φ N (unanimity N) T

def GroupProportionality (φ : GroupValue) : Prop :=
  ∀ N : Finset ℕ, N.Nonempty →
    ∀ S T : Finset ℕ, S ⊆ N → T ⊆ N → S.Nonempty → T.Nonempty →
      φ N (unanimity N) S / S.card = φ N (unanimity N) T / T.card

def IsDummyCoalition (N : Finset ℕ) (v : Game) (S : Finset ℕ) : Prop :=
  S ⊆ N ∧ ∀ T ⊆ N \ S, v (T ∪ S) = v T + v S

def DummyCoalitionAxiom (φ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S.Nonempty →
    IsDummyCoalition N v S → φ N v S = v S

/-- Marichal et al.'s generalized semivalues (p. 13); `q n s t` stands for `q^s_t(n)`. -/
def IsGeneralizedSemivalue (φ : GroupValue) : Prop :=
  ∃ q : ℕ → ℕ → ℕ → ℝ,
    (∀ n s, 1 ≤ s → s ≤ n →
      ∑ t ∈ Finset.range (n - s + 1), ((n - s).choose t : ℝ) * q n s t = 1) ∧
    ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      φ N v S = ∑ T ∈ (N \ S).powerset,
        q N.card S.card T.card * (v (T ∪ S) - v T)

def Corresponding (φ φhat : GroupValue) : Prop :=
  ∃ p : ℕ → ℕ → ℝ, AdmissibleWeights p ∧
    RepresentsGroupWeights φ p ∧ RepresentsSynergyWeights φhat p

def SameGroupValue (φ ψ : GroupValue) : Prop :=
  ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty → φ N v S = ψ N v S

def UniqueValue (target : GroupValue) (P : GroupValue → Prop) : Prop :=
  P target ∧ ∀ φ : GroupValue, P φ → SameGroupValue φ target

def ExistsUniqueValue (P : GroupValue → Prop) : Prop :=
  ∃ target : GroupValue, P target ∧ ∀ φ : GroupValue, P φ → SameGroupValue φ target

noncomputable def factorialWeight (n t : ℕ) : ℝ :=
  ((Nat.factorial (t - 1) * Nat.factorial (n - t) : ℕ) : ℝ) / Nat.factorial n

noncomputable def mergeWeight (n s t : ℕ) : ℝ :=
  ((Nat.factorial t * Nat.factorial (n - t - s) : ℕ) : ℝ) / Nat.factorial (n - s + 1)

end UnionShapley


