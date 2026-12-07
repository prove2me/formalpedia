-- Prove2me | Definitions.hex_ce.hex_cc.Def_TrapClifford_Reduce_Defs
-- name    : TrapClifford_Reduce_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:11.613478+00:00
-- url     : https://prove2.me/theorems/cecc6f14-9c6b-5cc8-b48e-c40350cbba39
-- title:
--   Running time of randomized algorithms, tensor powers $V^{\otimes k}$, encodings of matrix lists (Section 4)
-- statement:
--   A word-RAM machine **runs in time $T(n)$** on a family of inputs if it halts within $T(n)$ steps on every input of size parameter $n$ and every random tape. It is a **randomized polynomial-time algorithm running in time $T(n)$** if, moreover, $T(n)\le(n+2)^k$ for a constant $k$.
--
--   For an $m$-qubit operator $V$, the **tensor power** $V^{\otimes k}$ acts on $k\cdot m$ qubits grouped in $k$ consecutive blocks of $m$ qubits (qubit $j\,m+i$ is qubit $i$ of block $j$):
--   $$\langle y|V^{\otimes k}|x\rangle=\prod_{j}\langle y_j|V|x_j\rangle .$$
--   This is $C^{\otimes n}$ on $2n^2$ qubits in Theorems 4.7 and 4.8. Lists of matrices have a fixed word encoding (the concatenated entries).
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Section 4.2 (pp. 22–24); Section 4.3 (pp. 24–25)

import Mathlib
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit

set_option autoImplicit false

open Matrix

namespace TrapClifford

/-!
# Objects of the worst-case to average-case reductions (Section 4.2, 4.3)

Hhan–Lee, arXiv:2610.01848v1, pp. 22–25.
-/

/-- A classical randomized algorithm (a word-RAM machine) **runs in time `T(n)`** on the inputs
`X n` of size parameter `n`: it halts within `T(n)` steps on every such input and every random
tape. -/
def RunsWithin (M : Machine) (X : ℕ → Set (List ℕ)) (T : ℕ → ℕ) : Prop :=
  ∀ n, ∀ x ∈ X n, M.HaltsWithin n x (T n)

/-- A randomized polynomial-time algorithm running in time `T(n)`: `T` is polynomially bounded
and the machine runs in time `T(n)`. -/
def PolyTimeAlg (M : Machine) (X : ℕ → Set (List ℕ)) (T : ℕ → ℕ) : Prop :=
  (∃ k : ℕ, ∀ n, T n ≤ (n + 2) ^ k) ∧ RunsWithin M X T

/-- The `k`-fold tensor power `V^{⊗k}` of an `m`-qubit operator, on `k·m` qubits grouped into
`k` consecutive blocks of `m` qubits (qubit `j·m + i` is qubit `i` of block `j`). -/
noncomputable def tensorPow {m : ℕ} (V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (k : ℕ) :
    Matrix (Fin (k * m) → Bool) (Fin (k * m) → Bool) ℂ :=
  fun y x => ∏ j : Fin k, V (fun i => y (finProdFinEquiv (j, i))) (fun i => x (finProdFinEquiv (j, i)))

/-- Word encoding of a list of square matrices (concatenated entries). -/
noncomputable def encMats {F : Type} [Field F] [Fintype F] {n : ℕ}
    (As : List (Matrix (Fin n) (Fin n) F)) : List ℕ :=
  As.flatMap encMat

end TrapClifford


