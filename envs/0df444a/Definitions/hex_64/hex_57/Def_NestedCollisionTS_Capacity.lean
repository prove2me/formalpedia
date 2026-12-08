-- Prove2me | Definitions.hex_64.hex_57.Def_NestedCollisionTS_Capacity
-- name    : NestedCollisionTS_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:09.974569+00:00
-- url     : https://prove2.me/theorems/64573a81-a259-5c84-873d-996f8697f109
-- title:
--   Section 9.2: the sum-{y_H} ℓ-tuple capacity, the games FlipTest_{H,g} and AvgFlipTest, p_e-bounded flipping and L-slicing
-- statement:
--   - $Y_H$ is the set of valid $\ell$-tuples of $H$-sum $y_H$. $\mathsf{Cap}_{Y_H}(R)=\sum_{i\in Y_H}\mathbf 1\{R_i\neq0\}$.
--   - `USpaceAlg`: a uniform algorithm with register $Q$, initial basis state $q_0$ and a program with phase $H$-queries and $\mathsf{HaO}$ $G$-queries. `capacity yH q0 prog` is $K_{\{y_H\}}(\mathcal A)$ (Definition 9.2). In the purified picture $R$ holds $|\hat G\rangle$, so $R$ starts at $|0\dots0\rangle$ and $\mathsf{HaO}$ xors into it. $D$ holds $H$ in uniform superposition; the observable is diagonal in $D$, so the capacity is the average over $H$.
--   - `flipTest` is $\Pr[\mathcal B\text{ wins }\mathsf{FlipTest}^{\{y_H\}}_{H,g}]$ (Figure 10). Pick a uniformly random $i$; $R'$ starts at $|\hat g\rangle$ with entry $i$ replaced by $|0\rangle$; run $\mathcal B$ with $\mathsf{HaO}$ onto $R'$; win if $R'_i\ne0$ and $i\in Y_H$. `avgFlipTest` averages over uniform $H$, $g$ (the advice may depend on $H$, $g$).
--   - `PeBoundedFlipping`: $\mathsf{AvgFlipTest}^{\{y_H\}}\le p_e$ for every $\{y_H\}$. `IsSlicing`: the program is the concatenation of the slices. `sliceAdvice t` is the state of $Q$ after the earlier slices for fixed $H$, $g$ (phase picture, p. 57).
--   - `AStep.toQStep` turns a Section 8 algorithm $\mathcal B'$ into $\mathcal B$: unitaries become one-Kraus channels and `Output` becomes $\mathsf{HaO}$ (Claim 9.5).
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Section 9.2 (pp. 52-60), Definition 9.2, Figure 10

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

/-!
# Section 9.2: the sum-`{y_H}` ℓ-tuple capacity, FlipTest games, slicing

Hao, Huang, Liu, arXiv:2602.23763v3, Section 9.2 (pp. 52-62): Definition 9.2, Figure 10, the game
`AvgFlipTest`, `p_e`-bounded flipping and `L`-slicing.

A uniform space-`S` quantum algorithm `𝒜` with `H`-queries and `HaO` queries to
`G : [M]^ℓ → [2^k]` is a program (`QStep`, see `Def_NestedCollisionTS_Models`) on a register `Q`
with `|Q| ≤ 2^S` started from a basis state `q0`. The `H`-queries are phase queries; in the
purified picture of p. 52 the oracle register `D` holds `H` in uniform superposition and `R`
holds `|Ĝ⟩` in the Hadamard basis, so that `R` starts in `|0…0⟩ = N₀^{-M^ℓ/2} ∑_G |Ĝ⟩` and an
`HaO` query xors `(x, u)` into `R` (p. 53). The capacity observable is diagonal in `D` and `R`
(Definition 9.2), so `K_{y_H}(𝒜)` is the average over `H` of the expected number of entries
`i ∈ Y_H` of the measured `R` with `R_i ≠ 0`.

`Y_H` is the set of valid `ℓ`-tuples of `H`-sum `y_H` (reading: Definition 9.2 and Figure 10
write "ℓ-tuples with sum `y_H`", Figure 4 step 5(b) "valid and has sum `y_H`"; Claim 9.5 equates
the two games, so one set is used throughout, the valid tuples of Definition 6.1).

In the classical-oracle picture (p. 57) `H` and `g` are sampled first and an `HaO` query is the
phase oracle `(-1)^{⟨u, g(x)⟩}`; the advice of the `t`-th slice is the state of `Q` after the
earlier slices in this picture (`runPhase`).
-/

namespace NestedCollisionTS

open scoped Matrix

variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n k : ℕ}

/-- `i ∈ Y_H`: `i` is a valid `ℓ`-tuple with `H`-sum `y_H`. -/
def InYH (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (H : Fin M → Fin (2 ^ n)) (i : Tup M l) :
    Prop :=
  IsValid i ∧ tupleSum H i = yH H

instance (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (H : Fin M → Fin (2 ^ n)) (i : Tup M l) :
    Decidable (InYH yH H i) := by
  unfold InYH; infer_instance

/-- `Cap_{Y_H}(R) = ∑_{i ∈ Y_H} 1{R_i ≠ 0}` (Definition 9.2). -/
def capCount (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (H : Fin M → Fin (2 ^ n))
    (Rv : OutReg M l k) : ℕ :=
  (Finset.univ.filter fun i : Tup M l => InYH yH H i ∧ (Rv i).val ≠ 0).card

/-- A uniform quantum algorithm with `H`-queries and `HaO` queries to `G : [M]^ℓ → [2^k]`
(Section 9.2): register `Q`, initial basis state `q0`, program. -/
structure USpaceAlg (M l n k : ℕ) where
  /-- the working register `XUW` -/
  Q : Type
  [fQ : Fintype Q]
  [dQ : DecidableEq Q]
  /-- the initial basis state -/
  q0 : Q
  /-- the program -/
  prog : List (QStep Q M l n k)

attribute [instance] USpaceAlg.fQ USpaceAlg.dQ

/-- The initial state `|q0⟩⟨q0| ⊗ |0…0⟩⟨0…0|_R`. -/
noncomputable def initQR (q0 : Q) : Matrix (Q × OutReg M l k) (Q × OutReg M l k) ℂ :=
  proj (ket (q0, fun _ => 0))

/-- The sum-`{y_H}` `ℓ`-tuple capacity `K_{y_H}(𝒜) = ⟨φ_fin| K̂_{y_H} |φ_fin⟩` (Definition 9.2,
p. 54). -/
noncomputable def capacity (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (q0 : Q)
    (prog : List (QStep Q M l n k)) : ℝ :=
  avg fun H : Fin M → Fin (2 ^ n) =>
    ∑ z : Q × OutReg M l k, ((runWrite H prog (initQR q0)) z z).re * (capCount yH H z.2 : ℝ)

/-! ### Figure 10 and the average game -/

/-- The state of `R'` (one qubit per tuple) in step 3 of Figure 10: `|ĝ_{-i}⟩_{R'_{-i}} |0⟩_{R'_i}`,
`|ĝ⟩ = ⊗_j 2^{-1/2} ∑_{r ∈ {0,1}} (-1)^{g_j r} |r⟩`. -/
noncomputable def ghatMinus (g : Tup M l → Fin (2 ^ 1)) (i : Tup M l) : OutReg M l 1 → ℂ :=
  fun Rv => if (Rv i).val = 0 then
    ∏ j ∈ Finset.univ.erase i, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((g j).val * (Rv j).val)
    else 0

/-- `Pr[ℬ wins FlipTest^{y_H}_{H,g}]` (Figure 10, p. 58) for a non-uniform algorithm with
program `prog` on the register `Wk` and (mixed) advice `ρ` on `Wk`: a uniformly random index
`i ∈ [M]^ℓ`; `R'` is initialized to `|ĝ⟩` with entry `i` replaced by `|0⟩`; `ℬ` runs with
`H`-queries and `HaO` queries onto `R'`; the player wins if the measured `R'_i ≠ 0` and
`i ∈ Y_H`. -/
noncomputable def flipTest {Wk : Type} [Fintype Wk] [DecidableEq Wk]
    (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (H : Fin M → Fin (2 ^ n))
    (g : Tup M l → Fin (2 ^ 1)) (prog : List (QStep Wk M l n 1)) (ρ : Matrix Wk Wk ℂ) : ℝ :=
  ((Fintype.card (Tup M l) : ℝ))⁻¹ * ∑ i : Tup M l,
    if InYH yH H i then
      probIn (runWrite H prog (Matrix.kronecker ρ (proj (ghatMinus g i))))
        (fun z => (z.2 i).val ≠ 0)
    else 0

/-- `Pr[ℬ wins AvgFlipTest^{y_H}]` (p. 58): `FlipTest^{y_H}_{H,g}` with uniformly random `H`, `g`;
the advice may depend on `H` and `g`. -/
noncomputable def avgFlipTest {Wk : Type} [Fintype Wk] [DecidableEq Wk]
    (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (prog : List (QStep Wk M l n 1))
    (adv : (Fin M → Fin (2 ^ n)) → (Tup M l → Fin (2 ^ 1)) → Matrix Wk Wk ℂ) : ℝ :=
  avg fun Hg : (Fin M → Fin (2 ^ n)) × (Tup M l → Fin (2 ^ 1)) =>
    flipTest yH Hg.1 Hg.2 prog (adv Hg.1 Hg.2)

/-- `p_e`-bounded flipping (p. 59): the non-uniform algorithm wins `AvgFlipTest^{y_H}` with
probability at most `p_e` for every sequence `{y_H}`. -/
def PeBoundedFlipping {Wk : Type} [Fintype Wk] [DecidableEq Wk] (prog : List (QStep Wk M l n 1))
    (adv : (Fin M → Fin (2 ^ n)) → (Tup M l → Fin (2 ^ 1)) → Matrix Wk Wk ℂ) (pe : ℝ) : Prop :=
  ∀ yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n), avgFlipTest yH prog adv ≤ pe

/-- The advice of the `t`-th slice of an `L`-slicing (p. 57): the state of `Q` after running the
slices before `t` from `|q0⟩`, for fixed oracles `H`, `g` (classical-oracle picture). -/
noncomputable def sliceAdvice {L : ℕ} (q0 : Q) (segs : Fin L → List (QStep Q M l n 1))
    (t : Fin L) (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1)) : Matrix Q Q ℂ :=
  runPhase H g (((List.ofFn segs).take t.val).flatten) (proj (ket q0))

/-- `(ℬ₁, …, ℬ_L)` is an `L`-slicing of the program `prog` (p. 56): `prog` is the concatenation of
the slices, in order. -/
def IsSlicing {L : ℕ} (prog : List (QStep Q M l n 1)) (segs : Fin L → List (QStep Q M l n 1)) :
    Prop :=
  prog = (List.ofFn segs).flatten

/-! ### From a Section 8 algorithm to an algorithm with `HaO` queries (Claim 9.5) -/

/-- A unitary as a one-Kraus-operator channel. -/
noncomputable def unitaryChannel {Wk : Type} [Fintype Wk] [DecidableEq Wk] (U : Matrix Wk Wk ℂ)
    (hU : U ∈ Matrix.unitaryGroup Wk ℂ) : Channel Wk where
  ι := Unit
  K := fun _ => U
  tp := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

/-- The algorithm `ℬ` with `HaO` queries to `g` whose `Output`-version is the Section 8
algorithm `ℬ'` (Claim 9.5): the same unitaries and `H`-queries, every `Output` replaced by an
`HaO` query. -/
noncomputable def AStep.toQStep {Wk : Type} [Fintype Wk] [DecidableEq Wk] :
    AStep Wk M l n → QStep Wk M l n 1
  | .unitary U hU => .chan (unitaryChannel U hU)
  | .qH p => .qH p
  | .out p => .qG p

end NestedCollisionTS


