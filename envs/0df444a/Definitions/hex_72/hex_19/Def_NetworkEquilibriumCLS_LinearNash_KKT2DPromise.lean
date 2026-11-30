-- Prove2me | Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise
-- name    : NetworkEquilibriumCLS_LinearNash_KKT2DPromise
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:09:24.577831+00:00
-- url     : https://prove2.me/theorems/72199142-b2ad-4cd9-a274-0ae4a92e6885
-- title:
--   Promise 2D-KKT on the unit square (FGHS22, Def. 6)
-- statement:
--   The **promise version of the KKT problem on the unit square** (FGHS22, Definition 6 with $D=[0,1]^2$).
--
--   An instance consists of a precision $\varepsilon>0$, a Lipschitz constant $L>0$, and well-behaved arithmetic circuits (gates $+,-,\times,\min,\max,>$ and rational constants, with at most logarithmically many true multiplications on any path) computing a function $f:\mathbb R^2\to\mathbb R$ and a vector field $\nabla f:\mathbb R^2\to\mathbb R^2$. The *promise* is that the instance has no violation solutions on $D=[0,1]^2$: for all $x,y\in D$,
--   $$|f(x)-f(y)|\le L\|x-y\|,\qquad \|\nabla f(x)-\nabla f(y)\|\le L\|x-y\|,$$
--   $$\big|f(y)-f(x)-\langle\nabla f(x),y-x\rangle\big|\le \tfrac L2\|y-x\|^2 .$$
--   A solution is a rational point $x\in[0,1]^2$ satisfying the $\varepsilon$-KKT conditions for minimizing $f$ over the square: for $i=1,2$, if $x_i>0$ then $\partial_i f(x)\le\varepsilon$, and if $x_i<1$ then $\partial_i f(x)\ge-\varepsilon$.
--
--   FGHS22 prove that this problem is PPAD ∩ PLS-complete, hence CLS-complete, even in this promise form on $[0,1]^2$ (Theorem 5.1 with Theorem 6.1). It is the starting point of the CLS-hardness proof for 2D-linear-KKT in FGHS25 §4.3.
--
--   **Formalization Note** One shared gate list (the platform's `ArithmeticGate`, with the same well-behavedness bound as `CLSInstance.Valid`, but with two inputs and unclipped outputs) computes $f$ (output 0) and $\nabla f$ (outputs 1, 2). Norms are Euclidean. The $\varepsilon$-KKT condition uses the coordinatewise ($\ell_\infty$) form, which on the box is equivalent to the $\ell_\infty$ version of FGHS22's definition and is the form used in FGHS25.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 3.2.2, Definition 6 (KKT) and its violation solutions, pp. 20-21; promise version as used in Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4.3

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

noncomputable section

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-- One shared well-behaved arithmetic circuit with two inputs computing `f` (output 0) and the
two coordinates of `∇f` (outputs 1, 2), together with `ε` and the Lipschitz constant `L`. -/
structure KKTInstance where
  gates : List ArithmeticGate
  output : Fin 3 → ℕ
  epsilon : ℚ
  lipschitz : ℚ

def encKKT (C : KKTInstance) : List Bool :=
  encList gateCode C.gates ++ encList encNat (List.ofFn C.output) ++
    encRat C.epsilon ++ encRat C.lipschitz

/-- Unclipped value of output `j` at `x`. -/
def kktOut (C : KKTInstance) (x : Fin 2 → ℝ) (j : Fin 3) : ℝ :=
  (C.gates.foldl (fun prior g => prior ++ [gateEval (List.ofFn x) prior g]) []).getD (C.output j) 0

def kktF (C : KKTInstance) (x : Fin 2 → ℝ) : ℝ := kktOut C x 0

def kktGrad (C : KKTInstance) (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => kktOut C x ⟨i.val + 1, by omega⟩

def norm2 (v : Fin 2 → ℝ) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- Well-behaved circuits (FGHS22 Def. 3, as in `CLSInstance.Valid`), positive `ε, L`, and the
promise that no violation solution of FGHS22 Definition 6 exists on `D = [0,1]²`. -/
def KKTInstance.Valid (C : KKTInstance) : Prop :=
  0 < C.epsilon ∧ 0 < C.lipschitz ∧
  (∀ j : Fin C.gates.length, GateValid 2 j.val C.gates[j.val]) ∧
  (let complexities := C.gates.foldl (fun prior g => prior ++ [gateComplexity prior g]) []
   ∀ j, C.output j < C.gates.length ∧
    2 ^ (complexities[C.output j]?.getD (false,0)).2 ≤ (encList gateCode C.gates).length) ∧
  ∀ x y : Fin 2 → ℝ, InCube x → InCube y →
    |kktF C x - kktF C y| ≤ C.lipschitz * norm2 (x - y) ∧
    norm2 (kktGrad C x - kktGrad C y) ≤ C.lipschitz * norm2 (x - y) ∧
    |kktF C y - kktF C x - ∑ i, kktGrad C x i * (y i - x i)| ≤ C.lipschitz / 2 * norm2 (y - x) ^ 2

/-- Promise 2D-KKT on `[0,1]²` (FGHS22 Definition 6 with `D = [0,1]²`, promise version):
find a rational `x ∈ [0,1]²` satisfying the `ε`-KKT conditions coordinatewise. -/
def kkt2dSearch : SearchProblem where
  valid s := ∃ C : KKTInstance, C.Valid ∧ encKKT C = s
  answer s t := ∃ C : KKTInstance, C.Valid ∧ encKKT C = s ∧
    ∃ z : Fin 2 → ℚ, encVector z = t ∧
      BoxSigns (kktGrad C (fun i => (z i : ℝ))) (fun i => (z i : ℝ)) C.epsilon

end NetworkEquilibriumCLS.LinearNash.FGHS22


