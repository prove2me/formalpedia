-- Prove2me | Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork
-- name    : DisjointSubsys_Brickwork
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:06:54.79472+00:00
-- url     : https://prove2.me/theorems/437cd20c-d95a-5b65-8535-2302ac4a3a38
-- title:
--   Definition 1 — depth-$t$ brickwork random quantum circuits with periodic boundary conditions
-- statement:
--   **Definition 1** (Depth-$t$ random quantum circuits). Let $n$ be even. Depth-$t$ brickwork random quantum circuits with periodic boundary conditions on $n$ qudits are the unitaries $U_t=L_t\cdots L_1\in U(q^n)$, where
--   $$L_s=U_{0,1}\otimes U_{2,3}\otimes\cdots\otimes U_{n-2,n-1}\ (s\text{ odd}),\qquad L_s=U_{1,2}\otimes U_{3,4}\otimes\cdots\otimes U_{n-3,n-2}\otimes U_{n-1,0}\ (s\text{ even}),$$
--   each $U_{i,j}$ a two-qudit unitary acting on qudits $i,j$ and as the identity on the others. All $t\cdot n/2$ gates are independent and distributed according to the Haar measure $\mu$ on $U(q^2)$. The law of $U_t$ is the ensemble $\nu_t$; $U_t\sim\nu_t$ means $U_t$ is drawn from it.
--
--   **Formalization Note** A gate assignment is `g : Fin t → Fin (n/2) → U(q²)`, `g s j` the $j$-th gate of layer $s+1$; layer $s+1$ is odd iff $s$ is even. The $j$-th gate of an odd layer acts on sites $(2j,2j+1)$, of an even layer on $(2j+1,\,2j+2 \bmod n)$, the first site carrying the first tensor factor of $\mathbb C^q\otimes\mathbb C^q$. Since the $n/2$ pairs of a layer partition the sites, the layer has entries $\prod_j (U_j)_{(x_{a_j},x_{b_j}),(y_{a_j},y_{b_j})}$. The Haar measure is the published `QAdvFew_PoQOracle_Supplement_haarU` on `Matrix.unitaryGroup (Fin q × Fin q) ℂ`, and `gateLaw q n t` is the product of $t\cdot n/2$ copies. Probabilities and expectations over $U_t\sim\nu_t$ are written over `g ∼ gateLaw q n t` for the circuit `brickwork g`. The definition is used only for even $n$.
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Definition 1, p. 21

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States

/-!
# Depth-`t` brickwork random quantum circuits with periodic boundary conditions (Definition 1)

Fan, Hunter-Jones, Karch, Kum, Mittal, arXiv:2609.00126v1, Definition 1, p. 21.

`U_t = L_t ⋯ L_1` on `n` qudits (`n` even) arranged on a ring, where the layer `L_s` is
`U_{0,1} ⊗ U_{2,3} ⊗ ⋯ ⊗ U_{n−2,n−1}` for odd `s` and `U_{1,2} ⊗ U_{3,4} ⊗ ⋯ ⊗ U_{n−3,n−2} ⊗ U_{n−1,0}`
for even `s`. Every two-qudit gate is drawn independently from the Haar measure `µ` on `U(q²)`;
the Haar measure is the published `QAdvFew.PoQOracle.Supplement.haarU` on
`Matrix.unitaryGroup (Fin q × Fin q) ℂ`.

A gate assignment is `g : Fin t → Fin (n/2) → U(q²)`: `g s j` is the `j`-th gate of layer `s + 1`.
-/

noncomputable section

namespace DisjointSubsys

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement

/-- A two-qudit gate: an element of `U(q²)`, a unitary on `ℂ^q ⊗ ℂ^q` with basis `Fin q × Fin q`. -/
abbrev Gate (q : ℕ) := Matrix.unitaryGroup (Fin q × Fin q) ℂ

/-- First site of the `j`-th gate of a layer: `2j` in odd layers, `2j + 1` in even layers. -/
def gateFst (n : ℕ) (oddLayer : Bool) (j : Fin (n / 2)) : Fin n :=
  ⟨if oddLayer then 2 * j.val else 2 * j.val + 1, by have := j.isLt; split <;> omega⟩

/-- Second site of the `j`-th gate of a layer: `2j + 1` in odd layers, `2j + 2 mod n` in even
layers (the last even-layer gate is `U_{n−1,0}`, wrapping around the ring). -/
def gateSnd (n : ℕ) (oddLayer : Bool) (j : Fin (n / 2)) : Fin n :=
  ⟨if oddLayer then 2 * j.val + 1 else (2 * j.val + 2) % n, by
    have := j.isLt
    split
    · omega
    · exact Nat.mod_lt _ (by omega)⟩

/-- The layer `⊗_j U_{gateFst j, gateSnd j}` as a `q^n × q^n` matrix. For even `n` the `n/2` gate
pairs partition the `n` sites, so the tensor product of the gates is the matrix with entries
`∏_j (U_j)_{(x_{a_j}, x_{b_j}), (y_{a_j}, y_{b_j})}`. -/
def layerMatrix {q n : ℕ} (oddLayer : Bool) (gates : Fin (n / 2) → Gate q) :
    Matrix (Config q n) (Config q n) ℂ :=
  fun x y => ∏ j, (gates j : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (x (gateFst n oddLayer j), x (gateSnd n oddLayer j))
    (y (gateFst n oddLayer j), y (gateSnd n oddLayer j))

/-- The depth-`t` brickwork circuit `U_t = L_t ⋯ L_1` (Definition 1): layer `s + 1` (for
`s : Fin t`) is an odd layer iff `s` is even. -/
def brickwork {q n t : ℕ} (g : Fin t → Fin (n / 2) → Gate q) :
    Matrix (Config q n) (Config q n) ℂ :=
  (List.finRange t).foldl (fun U s => layerMatrix (decide (s.val % 2 = 0)) (g s) * U) 1

/-- The law of the gates of a depth-`t` random circuit: the `t · n/2` gates are independent and
Haar distributed on `U(q²)`. The ensemble `ν_t` of Definition 1 is the law of `brickwork g` for
`g` drawn from this measure; probabilities and expectations over `U_t ∼ ν_t` are written as
probabilities and expectations over `g`. -/
def gateLaw (q n t : ℕ) : Measure (Fin t → Fin (n / 2) → Gate q) :=
  Measure.pi fun _ : Fin t => Measure.pi fun _ : Fin (n / 2) => haarU (Fin q × Fin q)

end DisjointSubsys


