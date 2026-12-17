-- Prove2me | Definitions.hex_3c.hex_3c.Def_InterdepComplexity_Encoding
-- name    : InterdepComplexity_Encoding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:20:35.400416+00:00
-- url     : https://prove2.me/theorems/3c3c5523-9848-5557-84d7-b830ad882fc7
-- title:
--   Instances, their binary encoding and the input size $N=nk^nb$
-- statement:
--   An **instance** has $n\ge1$ agents, $k\ge1$ signals, an input kind (value or cost functions) and a table of positive rationals; $\rho$ and $\sigma$ are the instance's (eqs. (ρ), (σ)). $b$ is the largest bit length of a reduced numerator or denominator and $N=n\,k^n\,b$ (p. 8).
--
--   Encoding: a natural number is its binary digits (least significant first), each written $0d$, then the marker $10$; an integer adds a sign bit; a rational is numerator then denominator. The instance code is $n$, $k$, two kind bits, then for every profile in lexicographic order and every agent the code of the entry. Answers: allocation tables (`encTable`), vectors $x(s)$ (`encVector`), agents (`encAgent`), ratios (`encRat`); a query is the instance code followed by the profile (`encQuery`).
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, p. 2 and Section 2.3, p. 8

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses

namespace InterdepComplexity

/-!
# Instances, their bit encoding and the input size `N = n·k^n·b`

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 1.1 (p. 2, PDF 3) and Section 2.3, "Time complexity" (p. 8, PDF 9): "the input is a
bit-string describing the cost or value functions. Therefore, the input has size `N = n k^n b`,
where `b` denotes the maximum number of bits used to represent a value or a cost."

**Formalization Note.**
* An `Instance` is `n ≥ 1` agents, `k ≥ 1` signals (the standing assumptions `i ∈ [n]`,
  `s_i ∈ [k]` of p. 4), an input kind (`value`: the table is the value functions `v_i(s)`;
  `cost`: the cost functions `c_i(s)`) and the table `data i s ∈ ℚ_{>0}`. Values and costs are
  positive rationals given in binary (the paper's `ℝ_{>0}` restricted to the numbers a bit string
  can describe). `Instance.rho` and `Instance.sigma` are the paper's `ρ` and `σ` of the table.
* `b` (`Instance.bitLen`) is the largest bit length (`Nat.size`) of a numerator or denominator
  (reduced form) of an entry, and `N = n·k^n·b` (`Instance.size`).
* Encoding (one concrete self-delimiting binary code, of length `Θ(N)` up to the `O(log n +
  log k)` header): a natural number `m` is its binary digits (least significant first) each
  written as `0d`, then the end marker `10` (`encNat`, the code of `PvsNP.encodeLiteral`); an
  integer is a sign bit then `encNat |z|`; a rational is its reduced numerator then denominator.
  A table lists, for every profile in lexicographic order (`allProfiles`, first coordinate most
  significant) and every agent `0, …, n−1`, the code of the entry. The instance code is
  `encNat n ++ encNat k ++ (kind bit pair) ++ table`.
* Output codes: an allocation rule with rational entries is its table (`encTable`), a
  probability vector `x(s)` is the list of its `n` entries (`encVector`), an agent is
  `encNat i` (0-based), a ratio is `encRat`. A query `(instance, s)` is the instance code followed
  by `encNat s_1 ++ ⋯ ++ encNat s_n` (`encQuery`).
-/

/-- Whether the table of an instance holds value functions (good) or cost functions (chore). -/
inductive InputKind where
  | value
  | cost
  deriving DecidableEq

/-- An instance: `n ≥ 1` agents, `k ≥ 1` signals, an input kind and a table of positive
rationals (`data i s = v_i(s)` for `value`, `= c_i(s)` for `cost`). -/
structure Instance where
  n : ℕ
  k : ℕ
  n_pos : 0 < n
  k_pos : 0 < k
  kind : InputKind
  data : Fin n → Profile n k → ℚ
  data_pos : ∀ i s, 0 < data i s

/-- The table of an instance as real numbers. -/
def Instance.realData (I : Instance) : Fin I.n → Profile I.n I.k → ℝ :=
  fun i s => (I.data i s : ℝ)

/-- The performance ratios `ρ` of an instance, eq. (ρ). -/
noncomputable def Instance.rho (I : Instance) : Fin I.n → Profile I.n I.k → ℝ :=
  match I.kind with
  | .value => valueRatios I.realData
  | .cost => costRatios I.realData

/-- The signal orderings `σ` of an instance, eq. (σ). -/
def Instance.sigma (I : Instance) : SignalOrders I.n I.k :=
  match I.kind with
  | .value => valueOrders I.realData
  | .cost => costOrders I.realData

/-- The table is monotone in the paper's sense: non-decreasing values, non-increasing costs. -/
def Instance.IsMonotone (I : Instance) : Prop :=
  match I.kind with
  | .value => IsNondecreasing I.realData
  | .cost => IsNonincreasing I.realData

/-- The table is SOS (value or cost SOS according to its kind). -/
def Instance.IsSOS (I : Instance) : Prop :=
  match I.kind with
  | .value => IsSOSValues I.realData
  | .cost => IsSOSCosts I.realData

/-- `b`: the maximum number of bits of a numerator or denominator of an entry. -/
def Instance.bitLen (I : Instance) : ℕ :=
  Finset.univ.sup fun p : Fin I.n × Profile I.n I.k =>
    max (Nat.size (I.data p.1 p.2).num.natAbs) (Nat.size (I.data p.1 p.2).den)

/-- The input size `N = n·k^n·b` (p. 2, p. 8). -/
def Instance.size (I : Instance) : ℕ :=
  I.n * I.k ^ I.n * I.bitLen

/-- Self-delimiting binary code of a natural number: binary digits (least significant first)
each written `0d`, followed by the end marker `10`. -/
def encNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun d => [false, d]) ++ [true, false]

/-- Code of an integer: a sign bit (`true` for negative) followed by `encNat |z|`. -/
def encInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encNat z.natAbs

/-- Code of a rational: its reduced numerator, then its denominator. -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- All profiles of `[k]^n` in lexicographic order (first coordinate most significant). -/
def allProfiles : (n k : ℕ) → List (Profile n k)
  | 0, _ => [Fin.elim0]
  | n + 1, k => (List.finRange k).flatMap fun a => (allProfiles n k).map fun s => Fin.cons a s

/-- Code of a rational table `f : Fin n → Profile n k → ℚ`: for every profile (in the order of
`allProfiles`) the codes of the entries of agents `0, …, n−1`. -/
def encTable (n k : ℕ) (f : Fin n → Profile n k → ℚ) : List Bool :=
  (allProfiles n k).flatMap fun s => (List.finRange n).flatMap fun i => encRat (f i s)

/-- Code of the input kind. -/
def encKind : InputKind → List Bool
  | .value => [false, false]
  | .cost => [false, true]

/-- The input bit string of an instance. -/
def encInstance (I : Instance) : List Bool :=
  encNat I.n ++ encNat I.k ++ encKind I.kind ++ encTable I.n I.k I.data

/-- Code of a signal profile: `encNat s_1 ++ ⋯ ++ encNat s_n` (0-based signals). -/
def encProfile {n k : ℕ} (s : Profile n k) : List Bool :=
  (List.finRange n).flatMap fun i => encNat (s i).val

/-- The input of one query of a query problem: the instance and the queried profile `s`. -/
def encQuery (I : Instance) (s : Profile I.n I.k) : List Bool :=
  encInstance I ++ encProfile s

/-- Code of an agent (0-based). -/
def encAgent {n : ℕ} (i : Fin n) : List Bool :=
  encNat i.val

/-- Code of a vector of `n` rationals (an answer `x(s)` of a `Val_γ` or `Cst_γ` query). -/
def encVector {n : ℕ} (p : Fin n → ℚ) : List Bool :=
  (List.finRange n).flatMap fun i => encRat (p i)

/-- A rational table read as a real allocation rule. -/
def ratAlloc {n k : ℕ} (x : Fin n → Profile n k → ℚ) : AllocRule n k :=
  fun i s => (x i s : ℝ)

end InterdepComplexity


