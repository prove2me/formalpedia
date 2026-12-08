-- Prove2me | Definitions.hex_4d.hex_3e.Def_BrickworkShadows_Clifford
-- name    : BrickworkShadows_Clifford
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:22.678178+00:00
-- url     : https://prove2.me/theorems/4d3efd79-81b6-5c22-8fed-26d4397a05d6
-- title:
--   Clifford group modulo phase, its uniform three-fold twirl, and the local Clifford frame operator $S_{LC}$
-- statement:
--   A unitary $U$ on $k$ qubits is Clifford if $UW(v)U^\dagger\in\{\pm W(w),\pm iW(w)\}$ for every $v$. Clifford unitaries modulo global phase form a finite group ($|\mathrm{Cl}_n(2)|=d^2|\mathrm{Sp}_{2n}(2)|$, p. 22); $\mathbb E_{U\in\mathrm{Cl}_k(2)}$ is the uniform average over the classes, and $U^{\otimes3}XU^{\dagger\otimes3}$ does not depend on the representative. `cliffTwirl3 k X` $=\mathbb E_{U\in\mathrm{Cl}_k(2)}U^{\otimes3}XU^{\dagger\otimes3}$. Local Clifford shadows use $U=U_1\otimes\cdots\otimes U_N$ with independent uniformly random single-qubit Clifford classes; `lcFrameElem N u v` $=(u|S_{LC}|v)$, with the same frame-operator formula as for brickwork circuits.
--
--   **Formalization Note** The uniform average over a type is $(\mathrm{Nat.card})^{-1}\sum^{\mathrm f}$ (`finsum`); finiteness of the Clifford classes is a fact to be proved, not an assumption (were it infinite, the average would be $0$ and the theorems false, not vacuous).
-- source:
--   arXiv:2211.09835v2, App. C, Lemma 7 and proof, pp. 21-22; Sec. 4, p. 10; App. A.1, pp. 16-17

import Mathlib
import Definitions.hex_0b.hex_40.Def_BrickworkShadows_Pauli
import Definitions.hex_99.hex_18.Def_BrickworkShadows_FrameOperator

/-!
# The Clifford group modulo phase, its uniform average, and local Clifford shadows

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, App. C, Lemma 7 and its proof, pp. 21-22
(`Cl_n(2)`, `E_{U∈Cl_n(2)}`); Sec. 4, p. 10, and App. A.1, pp. 16-17 (local Clifford shadows,
`S_LC`).

* `IsClifford U`: the unitary `U` on `k` qubits maps every Pauli operator to a Pauli operator up to a
  phase in `{±1, ±i}`: `U W(v) U† = c W(w)`.
* `CliffClass k`: Clifford unitaries modulo global phase (`U ∼ V` iff `U = c V`), the finite group
  over which the paper averages (`|Cl_n(2)| = d²|Sp_{2n}(2)|`, p. 22). `rep q` is a representative.
  The conjugations `U^{⊗t}(·)U^{†⊗t}` do not depend on the representative.
* `unifAvg f = (1/|α|) Σ_a f(a)`, the uniform average over a finite type (written with `Nat.card`
  and `finsum`; finiteness of the Clifford classes is a fact, not an assumption).
* `cliffTwirl3 k X = E_{U ∈ Cl_k(2)} U^{⊗3} X U^{†⊗3}` (Eqs. (60), (61)), entrywise, with
  `U^{⊗3} = (U ⊗ U) ⊗ U`.
* Local Clifford ensemble: `U = U₁ ⊗ ⋯ ⊗ U_N` with independent uniformly random single-qubit
  Clifford classes; `lcFrameElem N u v = (u|S_LC|v)` is defined with the same frame-operator
  formula as the brickwork one (`pauliElemE`).
-/

open scoped Kronecker
open Matrix

namespace BrickworkShadows

/-- `U` is a Clifford unitary on `k` qubits: `U W(v) U† ∈ {±W(w), ±iW(w)}` for every `v`. -/
def IsClifford {k : ℕ} (U : Matrix.unitaryGroup (Basis k) ℂ) : Prop :=
  ∀ v : PauliLabel k, ∃ w : PauliLabel k, ∃ c : ℂ,
    (c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I) ∧
    (U : Op k) * W v * star (U : Op k) = c • W w

/-- The Clifford group `Cl_k(2)` (as unitaries, with all global phases). -/
def CliffordGroup (k : ℕ) := {U : Matrix.unitaryGroup (Basis k) ℂ // IsClifford U}

/-- Equality up to a global phase. -/
def phaseRel (k : ℕ) (U V : CliffordGroup k) : Prop :=
  ∃ c : ℂ, ((U.1 : Matrix.unitaryGroup (Basis k) ℂ) : Op k) = c • ((V.1 : _) : Op k)

/-- The Clifford group modulo global phase. -/
def CliffClass (k : ℕ) := Quot (phaseRel k)

/-- A representative unitary of a Clifford class. -/
noncomputable def CliffClass.rep {k : ℕ} (q : CliffClass k) : Op k :=
  ((Quot.out q).1 : Op k)

/-- The uniform average `(1/|α|) Σ_a f(a)` over a finite type. -/
noncomputable def unifAvg {α : Type*} (f : α → ℂ) : ℂ := (Nat.card α : ℂ)⁻¹ * ∑ᶠ a, f a

/-- `U^{⊗3} = (U ⊗ U) ⊗ U`. -/
def tensorCube {k : ℕ} (U : Op k) :
    Matrix ((Basis k × Basis k) × Basis k) ((Basis k × Basis k) × Basis k) ℂ :=
  (U ⊗ₖ U) ⊗ₖ U

/-- The Clifford three-fold twirl `E_{U∈Cl_k(2)} U^{⊗3} X U^{†⊗3}` (uniform over classes). -/
noncomputable def cliffTwirl3 (k : ℕ)
    (X : Matrix ((Basis k × Basis k) × Basis k) ((Basis k × Basis k) × Basis k) ℂ) :
    Matrix ((Basis k × Basis k) × Basis k) ((Basis k × Basis k) × Basis k) ℂ :=
  fun a b => unifAvg fun q : CliffClass k =>
    (tensorCube q.rep * X * (tensorCube q.rep)ᴴ) a b

/-- The local Clifford unitary `U₁ ⊗ ⋯ ⊗ U_N` for single-qubit Clifford classes `c j`. -/
noncomputable def lcUnitary {N : ℕ} (c : Fin N → CliffClass 1) : Op N :=
  fun a b => ∏ j, (c j).rep (fun _ => a j) (fun _ => b j)

/-- The local Clifford frame-operator matrix element `(u|S_LC|v)` (uniform independent
single-qubit Clifford classes). -/
noncomputable def lcFrameElem (N : ℕ) (u v : PauliLabel N) : ℂ :=
  pauliElemE (unifAvg (α := Fin N → CliffClass 1)) lcUnitary u v

end BrickworkShadows


