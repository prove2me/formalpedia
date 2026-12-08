-- Prove2me | Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks
-- name    : BrickworkShadows_SupportedBricks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:34.363479+00:00
-- url     : https://prove2.me/theorems/b4196169-88eb-50cb-9793-2396e1f1de26
-- title:
--   Supported bricks $\tilde v$, the brickwork partition $\mathrm{part}_{BW}(v)$, $|\tilde v|$, fully and half supported bricks
-- statement:
--   For $n=2M$ qubits, $\tilde v_j=\mathrm{wt}(v)_{2j+1}\vee\mathrm{wt}(v)_{2j+2\bmod 2M}$ (Eq. (8), 0-based), and for open boundary conditions $\tilde v_{M-1}=0$. $\mathrm{part}_{BW}(v)$ is the multiset of the sizes of the one-components (maximal runs of consecutive ones) of $\tilde v$, read cyclically for periodic and linearly for open boundary conditions; all ones (periodic) gives $\{M\}$, the paper's $(n/2)$. $|\tilde v|$ is the number of supported bricks. Brick $j$ is fully supported if $\mathrm{wt}(v)_{2j+1}\wedge\mathrm{wt}(v)_{2j+2}$ and half supported if $\mathrm{wt}(v)_{2j+1}\veebar\mathrm{wt}(v)_{2j+2}$ (indices mod $2M$).
--
--   **Formalization Note** The paper's sequence $\mathrm{part}_{BW}(v)$ has a non-unique order, so it is a multiset. Runs are computed on the list of $\tilde v$: cyclic runs rotate the list to end at its first zero. Checked on Fig. 2: $\tilde v=(1,0,1,0,1)$ gives $\{1,2\}$.
-- source:
--   arXiv:2211.09835v2, Sec. 3, Eq. (8), pp. 4-5, Fig. 2; Sec. 4, p. 11

import Mathlib
import Definitions.hex_0b.hex_40.Def_BrickworkShadows_Pauli
import Definitions.hex_56.hex_7b.Def_BrickworkShadows_LocalOp
import Definitions.hex_21.hex_9d.Def_BrickworkShadows_Circuit

/-!
# Supported bricks `ṽ`, the brickwork partition `part_BW(v)`, fully and half supported bricks

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, Sec. 3, Eq. (8), pp. 4-5 and Fig. 2;
Sec. 4, p. 11 (fully / half supported bricks).

For `n = 2M` qubits and a Pauli label `v` (0-based qubits; the paper's brick `i ∈ [n/2]` on qubits
`(2i, 2i+1)` is brick `j = i − 1` on `(2j+1, 2j+2 mod 2M)` here):
* `vtilde β M v j = wt(v)_{2j+1} ∨ wt(v)_{2j+2 mod 2M}` (Eq. (8)); for open boundary conditions the
  last entry is `0` (`ṽ_{n/2} ≡ 0`).
* `partBW β M v` is the multiset of the sizes of the one-components (maximal runs of consecutive
  ones) of `ṽ`, consecutive w.r.t. the boundary conditions: cyclically for periodic, linearly for
  open. The paper's sequence is "non-unique" in its order, hence a multiset. All ones (periodic)
  gives `{M}`, the paper's `(n/2)`; `ṽ = 0` gives the empty multiset.
* `numSupported β M v = |ṽ|`, the number of supported bricks.
* brick `j` is fully supported if `wt(v)_{2j+1} ∧ wt(v)_{2j+2}`, half supported if
  `wt(v)_{2j+1} ⊻ wt(v)_{2j+2}` (indices mod `2M`).
-/

namespace BrickworkShadows

/-- Sizes of the maximal runs of `true` in a list (read linearly). -/
def linearRuns (l : List Bool) : Multiset ℕ :=
  (((l.splitOn false).map List.length).filter (· ≠ 0) : List ℕ)

/-- Sizes of the maximal runs of `true` in a list read cyclically: if the list contains a `false`,
rotate it so that it ends at its first `false` and read linearly; an all-`true` nonempty list is one
run of its length. -/
def cyclicRuns (l : List Bool) : Multiset ℕ :=
  if false ∈ l then linearRuns (l.rotate (l.idxOf false + 1))
  else if l = [] then 0 else {l.length}

/-- The vector of supported bricks `ṽ ∈ F₂^{n/2}` (Eq. (8)). -/
def vtilde (β : Boundary) (M : ℕ) (v : PauliLabel (2 * M)) (j : Fin M) : Bool :=
  match β with
  | .periodic => wt v (shiftLo M j) || wt v (shiftHi M j)
  | .openBC => if j.val + 1 < M then wt v (shiftLo M j) || wt v (shiftHi M j) else false

/-- The partition of the brickwork support `part_BW(v)`: the multiset of sizes of the
one-components of `ṽ` (cyclic for periodic, linear for open boundary conditions). -/
def partBW (β : Boundary) (M : ℕ) (v : PauliLabel (2 * M)) : Multiset ℕ :=
  match β with
  | .periodic => cyclicRuns (List.ofFn (vtilde .periodic M v))
  | .openBC => linearRuns (List.ofFn (vtilde .openBC M v))

/-- `|ṽ|`, the Hamming weight of `ṽ` (the number of supported bricks). -/
def numSupported (β : Boundary) (M : ℕ) (v : PauliLabel (2 * M)) : ℕ :=
  (Finset.univ.filter fun j => vtilde β M v j = true).card

/-- Brick `j` of the second layer is fully supported: `wt(v)_{2j+1} ∧ wt(v)_{2j+2 mod 2M}`. -/
def fullySupported (M : ℕ) (v : PauliLabel (2 * M)) (j : Fin M) : Prop :=
  wt v (shiftLo M j) = true ∧ wt v (shiftHi M j) = true

/-- Brick `j` of the second layer is half supported: `wt(v)_{2j+1} ⊻ wt(v)_{2j+2 mod 2M}`. -/
def halfSupported (M : ℕ) (v : PauliLabel (2 * M)) (j : Fin M) : Prop :=
  xor (wt v (shiftLo M j)) (wt v (shiftHi M j)) = true

end BrickworkShadows

namespace BrickworkShadows

instance (M : ℕ) (v : PauliLabel (2 * M)) (j : Fin M) : Decidable (fullySupported M v j) := by
  unfold fullySupported; infer_instance

instance (M : ℕ) (v : PauliLabel (2 * M)) (j : Fin M) : Decidable (halfSupported M v j) := by
  unfold halfSupported; infer_instance

end BrickworkShadows


