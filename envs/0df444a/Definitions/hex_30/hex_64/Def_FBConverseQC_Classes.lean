-- Prove2me | Definitions.hex_30.hex_64.Def_FBConverseQC_Classes
-- name    : FBConverseQC_Classes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:23.345918+00:00
-- url     : https://prove2.me/theorems/3064c599-d76e-5ff9-b1be-cbddd41db51f
-- title:
--   Classes of bipartite operations $\mathbf L\subset\mathbf{LC1}\subset\mathbf{PPT}\subset\mathbf{ALL}$, measurement operations, closure properties and test sets $\mathbf T^{\Omega}(A{:}B)$
-- statement:
--   A **class of operations** $\Omega$ is a predicate on bipartite linear maps $\mathcal N_{A'B'|AB}:L(A\otimes B)\to L(A'\otimes B')$ for all finite systems; Alice holds the first factor ($A$, $A'$), Bob the second. $\mathrm{ops}^\Omega(A{:}B\to A'{:}B')$ is the set of operations (CPTP maps) satisfying $\Omega$; $\mathrm{mops}^\Omega$ its **measurement operations**, whose output is diagonal in the classical (product) basis for every input.
--
--   * $\mathbf{ALL}$: every operation. $\mathbf L$ (5): $\sum_r p_r\,\mathcal F(r)_{A'|A}\otimes\mathcal D(r)_{B'|B}$ with operations $\mathcal F(r),\mathcal D(r)$ and a finite probability vector $p$. $\mathbf{LC1}$ (4): $\sum_a\mathcal F(a)_{A'|A}\otimes\mathcal D(a)_{B'|B}$ with $\{\mathcal F(a)\}$ a finite instrument on Alice's side and operations $\mathcal D(a)$ on Bob's. $\mathbf{PPT}$: operations with $t_{B'}\circ\mathcal N\circ t_B$ completely positive.
--   * "$\Omega$ contains $\Omega'$": every map of $\Omega'$ belongs to $\Omega$. "$\Omega$ is closed under composition": $\mathcal M\circ\mathcal N\in\Omega$ whenever $\mathcal N,\mathcal M\in\Omega$ are composable.
--   * **Test set** (27): $\mathbf T^\Omega(A{:}B)$ is the set of $T_{AB}=\mathcal M^\dagger\big(\sum_{a,b}T(a,b)|a\rangle\langle a|_{A'}\otimes|b\rangle\langle b|_{B'}\big)$ with $\mathcal M\in\mathrm{mops}^\Omega(A{:}B\to A'{:}B')$ for arbitrary finite $A',B'$ and $0\le T(a,b)\le1$.
--   * **Instrument closure** of $\Omega$ (used by Theorem 22): for every finite instrument $\{\mathcal N(j)\}$ on Alice's system $\tilde A\to\tilde A$ and tests $T(j)\in\mathbf T^\Omega(\tilde A{:}B)$, $\sum_j(\mathcal N(j)^\dagger\otimes\mathrm{id}_B)(T(j))\in\mathbf T^\Omega(\tilde A{:}B)$: Alice applies the instrument, tells Bob $j$, and they apply the test $T(j)$ (the construction (86)-(91)).
--
--   **Formalization Note** The arbitrary finite outcome systems $A',B'$ of a measurement operation are encoded as $\mathrm{Fin}\,m$, $\mathrm{Fin}\,k$ (every finite system is isomorphic to one of these). A class is any predicate; theorems intersect it with the CPTP maps through $\mathrm{ops}^\Omega$. Instrument closure is not printed as a definition in the paper; it names the closure property that the proof of Theorem 22 invokes ("one-way classical communication followed by operations in class $\Omega$"), see that item.
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Section II A, Eqs. (4)-(6), pp. 2-3; Section II B, Eq. (27), p. 4

import Mathlib
import Definitions.hex_89.hex_b9.Def_FBConverseQC_Operations

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace FBConverseQC

/-!
# Classes of bipartite operations, measurement operations and test sets

Matthews, Wehner, arXiv:1210.4722v2, Section II A (pp. 2-3), Eqs. (4)-(6), and Section II B
(p. 4), Eq. (27).

A *class of operations* `Ω` is a predicate on bipartite linear maps
`N_{A′B′|AB} : L(A ⊗ B) → L(A′ ⊗ B′)` for all finite systems; Alice holds the first factor
(`A`, `A′`) and Bob the second (`B`, `B′`). `ops^Ω(A:B → A′:B′)` is the set of operations
(CPTP maps) satisfying `Ω`.
-/

/-- A class of bipartite operations: for all finite systems `A, B, A′, B′`, a predicate on the
linear maps `L(AB) → L(A′B′)`. -/
abbrev OpClass :=
  ∀ (x y x' y' : Type) [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y'], QMap (x × y) (x' × y') → Prop

variable {x y x' y' : Type} [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
  [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']

/-- A measurement operation (p. 2): for every input its output is diagonal in the classical
(product) basis of the output system. -/
def IsMeasurementOp {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (M : QMap s t) : Prop :=
  ∀ (X : Matrix s s ℂ) (o o' : t), o ≠ o' → M X o o' = 0

/-- `ops^Ω(A:B → A′:B′)`: the operations (CPTP maps) belonging to the class `Ω`. -/
def IsOp (Ω : OpClass) (N : QMap (x × y) (x' × y')) : Prop :=
  IsCPTP N ∧ Ω x y x' y' N

/-- `mops^Ω(A:B → A′:B′)`: the measurement operations in `ops^Ω(A:B → A′:B′)`. -/
def IsMop (Ω : OpClass) (M : QMap (x × y) (x' × y')) : Prop :=
  IsOp Ω M ∧ IsMeasurementOp M

/-- The class `ALL` of all operations. -/
def classALL : OpClass := fun _ _ _ _ _ _ _ _ _ _ _ _ N => IsCPTP N

/-- The class `L` (Eq. (5)): local operations and (finite) shared randomness,
`N = Σ_r p_r F(r)_{A′|A} ⊗ D(r)_{B′|B}` with `F(r), D(r)` operations and `p` a probability vector. -/
def classL : OpClass := fun x y x' y' _ _ _ _ _ _ _ _ N =>
  ∃ (m : ℕ) (p : Fin m → ℝ) (F : Fin m → QMap x x') (D : Fin m → QMap y y'),
    (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1 ∧ (∀ r, IsCPTP (F r)) ∧ (∀ r, IsCPTP (D r)) ∧
      N = ∑ r, (p r : ℂ) • tensorMap (F r) (D r)

/-- The class `LC1` (Eq. (4)): local operations and one-way classical communication from Alice to
Bob, `N = Σ_a F(a)_{A′|A} ⊗ D(a)_{B′|B}` with `{F(a)}` an instrument on Alice's side (finitely many
outcomes) and each `D(a)` an operation on Bob's side. -/
def classLC1 : OpClass := fun x y x' y' _ _ _ _ _ _ _ _ N =>
  ∃ (m : ℕ) (F : Fin m → QMap x x') (D : Fin m → QMap y y'),
    IsInstrument F ∧ (∀ a, IsCPTP (D a)) ∧ N = ∑ a, tensorMap (F a) (D a)

/-- The class `PPT` (p. 2): operations `N` such that `t_{B′|B′} ∘ N ∘ t_{B|B}` is completely
positive (`t` the partial transpose on Bob's factor in the classical basis). -/
def classPPT : OpClass := fun x y x' y' _ _ _ _ _ _ _ _ N =>
  IsCPTP N ∧ IsCP (ptransposeMap x' y' ∘ₗ N ∘ₗ ptransposeMap x y)

/-- `Ω′ ⊆ Ω`: every map in the class `Ω′` belongs to `Ω` (e.g. "`Ω` contains `L`"). -/
def ClassContains (Ω Ω' : OpClass) : Prop :=
  ∀ (x y x' y' : Type) [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y'] (N : QMap (x × y) (x' × y')),
    Ω' x y x' y' N → Ω x y x' y' N

/-- `Ω` is closed under composition (Proposition 4): if `N : AB → A′B′` and
`M : A′B′ → A″B″` belong to `Ω`, so does `M ∘ N`. -/
def ClosedUnderComp (Ω : OpClass) : Prop :=
  ∀ (x y x' y' x'' y'' : Type) [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y]
    [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']
    [Fintype x''] [DecidableEq x''] [Fintype y''] [DecidableEq y'']
    (N : QMap (x × y) (x' × y')) (M : QMap (x' × y') (x'' × y'')),
    Ω x y x' y' N → Ω x' y' x'' y'' M → Ω x y x'' y'' (M ∘ₗ N)

/-- `T^Ω(A:B)` (Eq. (27)): the tests `T_{AB} = M†(Σ_{a,b} T(a,b) |a⟩⟨a|_{A′} ⊗ |b⟩⟨b|_{B′})`
implementable by a measurement operation `M ∈ mops^Ω(A:B → A′:B′)` followed by a classical test
`T : A′ × B′ → [0,1]` on the joint outcome. The arbitrary finite outcome systems `A′, B′` are
`Fin m, Fin k`. -/
def testSet (Ω : OpClass) (x y : Type) [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] :
    Set (Matrix (x × y) (x × y) ℂ) :=
  {T | ∃ (m k : ℕ) (M : QMap (x × y) (Fin m × Fin k)) (t : Fin m × Fin k → ℝ),
    IsMop Ω M ∧ (∀ o, 0 ≤ t o ∧ t o ≤ 1) ∧
      T = adjointMap M (Matrix.diagonal fun o => (t o : ℂ))}

/-- Closure of the test set `T^Ω(Ã:B)` under Alice-side instrument preprocessing (the construction
(86)-(91) in the proof of Theorem 22): for every finite instrument `{N(j)}_{j}` on Alice's system
`Ã → Ã` and tests `T(j) ∈ T^Ω(Ã:B)`, the test `Σ_j (N(j)† ⊗ id_B)(T(j))` (Alice applies the
instrument, sends `j` to Bob, then they apply the test `T(j)`) lies in `T^Ω(Ã:B)`. -/
def InstrumentClosed (Ω : OpClass) : Prop :=
  ∀ (x y : Type) [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] (m : ℕ)
    (N : Fin m → QMap x x) (T : Fin m → Matrix (x × y) (x × y) ℂ),
    IsInstrument N → (∀ j, T j ∈ testSet Ω x y) →
      ∑ j, tensorMap (adjointMap (N j)) LinearMap.id (T j) ∈ testSet Ω x y

end FBConverseQC


