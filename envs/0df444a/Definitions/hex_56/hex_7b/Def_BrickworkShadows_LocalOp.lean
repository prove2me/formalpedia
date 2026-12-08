-- Prove2me | Definitions.hex_56.hex_7b.Def_BrickworkShadows_LocalOp
-- name    : BrickworkShadows_LocalOp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:05.619579+00:00
-- url     : https://prove2.me/theorems/567b4f90-0a32-5c73-b5dd-7da94208730a
-- title:
--   Operators placed on disjoint qubit pairs and single sites; brick positions of the two layers
-- statement:
--   `localOp lo hi s B C` is the operator on $N$ sites (local space $T$) acting as $B_j$ on the site pair $(\mathrm{lo}_j,\mathrm{hi}_j)$, as $C_l$ on the single site $s_l$, and as the identity on every other site; for pairwise disjoint pairs and sites, as in every use here, it is the tensor product of the local factors. Brick positions for $n=2M$ qubits, 0-based: the first (aligned) layer acts on $(2j,2j+1)$, $j<M$ (the paper's $(2i-1,2i)$); the second (shifted) layer acts on $(2j+1,(2j+2)\bmod 2M)$, $j<M$, for periodic boundary conditions (the paper's $(2i,2i+1)$ with $n+1\equiv1$), and on $(2j+1,2j+2)$, $j<M-1$, for open boundary conditions; the edge qubits are $0$ and $2M-1$ (the paper's $1$ and $n$).
-- source:
--   arXiv:2211.09835v2, Sec. 3, p. 4, Fig. 1, p. 5; Eqs. (15)-(16), (28)-(30), (33)-(34), pp. 7-9

import Mathlib

/-!
# Operators placed on disjoint pairs and single sites, and the brick positions

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, Sec. 3, p. 4 and Fig. 1, p. 5 (brick
positions); Eqs. (15), (16), (28)-(30), (33)-(34), pp. 7-9 (operators on two copies built from
local factors).

`localOp lo hi s B C` is the operator on `Fin N` sites with local space `T` that acts as `B j` on the
site pair `(lo j, hi j)`, as `C l` on the single site `s l`, and as the identity on every site not
listed. When the listed pairs and single sites are pairwise disjoint (which holds for every use in
this mission) this is the tensor product of the local factors, written as the product of their
entries.

Brick positions (0-based; the paper's 1-based qubit `k` is `k − 1` here), for `n = 2M` qubits:
* first (aligned) layer: pairs `(2j, 2j+1)`, `j < M` (the paper's `(2i−1, 2i)`, `i ∈ [n/2]`);
* second (shifted) layer, periodic: pairs `(2j+1, (2j+2) mod 2M)`, `j < M` (the paper's
  `(2i, 2i+1)` with `n + 1 ≡ 1`);
* second layer, open: pairs `(2j+1, 2j+2)`, `j < M − 1` (qubits `0` and `2M−1`, the paper's `1`
  and `n`, are untouched);
* the edge qubits `0` and `2M − 1`.
-/

namespace BrickworkShadows

/-- The operator acting as `B j` on the pair `(lo j, hi j)`, as `C l` on the site `s l`, and as the
identity on every other site. -/
def localOp {T : Type} [DecidableEq T] {N K L : ℕ} (lo hi : Fin K → Fin N) (s : Fin L → Fin N)
    (B : Fin K → Matrix (T × T) (T × T) ℂ) (C : Fin L → Matrix T T ℂ) :
    Matrix (Fin N → T) (Fin N → T) ℂ :=
  fun a b =>
    (∏ j, B j (a (lo j), a (hi j)) (b (lo j), b (hi j))) *
    (∏ l, C l (a (s l)) (b (s l))) *
    ∏ q ∈ Finset.univ.filter (fun q => (∀ j, lo j ≠ q) ∧ (∀ j, hi j ≠ q) ∧ (∀ l, s l ≠ q)),
      (if a q = b q then 1 else 0)

/-- Lower qubit `2j` of the `j`-th brick of the first (aligned) layer. -/
def alignLo (M : ℕ) (j : Fin M) : Fin (2 * M) := ⟨2 * j.val, by omega⟩

/-- Upper qubit `2j + 1` of the `j`-th brick of the first (aligned) layer. -/
def alignHi (M : ℕ) (j : Fin M) : Fin (2 * M) := ⟨2 * j.val + 1, by omega⟩

/-- Lower qubit `2j + 1` of the `j`-th brick of the second (shifted) layer. -/
def shiftLo (M : ℕ) (j : Fin M) : Fin (2 * M) := ⟨2 * j.val + 1, by omega⟩

/-- Upper qubit `(2j + 2) mod 2M` of the `j`-th brick of the second layer (periodic: the last brick
acts on `(2M − 1, 0)`, the paper's `(n, 1)`). -/
def shiftHi (M : ℕ) (j : Fin M) : Fin (2 * M) :=
  ⟨(2 * j.val + 2) % (2 * M), Nat.mod_lt _ (by have := j.isLt; omega)⟩

/-- Lower qubit `2j + 1` of the `j`-th brick (`j < M − 1`) of the open second layer. -/
def openLo (M : ℕ) (j : Fin (M - 1)) : Fin (2 * M) := ⟨2 * j.val + 1, by omega⟩

/-- Upper qubit `2j + 2` of the `j`-th brick (`j < M − 1`) of the open second layer. -/
def openHi (M : ℕ) (j : Fin (M - 1)) : Fin (2 * M) := ⟨2 * j.val + 2, by omega⟩

/-- The first qubit `0` (the paper's qubit `1`). -/
def firstQ (M : ℕ) [NeZero M] : Fin (2 * M) := ⟨0, by have := NeZero.pos M; omega⟩

/-- The last qubit `2M − 1` (the paper's qubit `n`). -/
def lastQ (M : ℕ) [NeZero M] : Fin (2 * M) := ⟨2 * M - 1, by have := NeZero.pos M; omega⟩

end BrickworkShadows


