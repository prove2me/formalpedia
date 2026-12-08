-- Prove2me | Definitions.hex_30.hex_5b.Def_BrickworkShadows_TwoCopyTraces
-- name    : BrickworkShadows_TwoCopyTraces
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:01.892561+00:00
-- url     : https://prove2.me/theorems/305b870f-a1c1-5a0f-a731-6eeb965ca305
-- title:
--   Two-copy traces $t_{pb}(n)$, $t_{ob}(n)$ (Eqs. (15)-(16)) and the traces of Lemmas 4 and 5
-- statement:
--   Each qubit carries two copies $\mathbb C^2\otimes\mathbb C^2$; $F$ swaps the two copies of a qubit, $F_{(2)}=F\otimes F$ on a brick, $\mathbb 1_4$ is the identity on one qubit's two copies. For $n=2M$: $t_{pb}(n)=\mathrm{Tr}[(\mathbb 1+F_{(2)})^{\otimes M}D_{(2)}(4F_{(2)}-\mathbb 1)^{\otimes M}D_{(2)}^{-1}]$ with the first factor on the aligned and the second on the shifted pairs; $t_{ob}(n)=\mathrm{Tr}[(\mathbb 1+F_{(2)})^{\otimes M}\{\mathbb 1_4\otimes(4F_{(2)}-\mathbb 1)^{\otimes(M-1)}\otimes\mathbb 1_4\}]$. Lemma 4: $t_k(n)=\mathrm{Tr}[X_k(4F_{(2)}-\mathbb 1)^{\otimes M}]$ with $X_k=A\otimes(\mathbb 1+F_{(2)})^{\otimes(M-1)}\otimes B$ ($A$ on qubit $1$, bricks on $(2,3),\dots,(n-2,n-1)$, $B$ on qubit $n$; $(A,B)=(\mathbb 1,\mathbb 1),(F,F),(\mathbb 1,F)$). Lemma 5, on $n-1$ qubits: $t_k(n)=\mathrm{Tr}[\{A\otimes(\mathbb 1+F_{(2)})^{\otimes(M-1)}\}\{(4F_{(2)}-\mathbb 1)^{\otimes(M-1)}\otimes\mathbb 1_4\}]$, $A=\mathbb 1_4$ or $F$.
--
--   **Formalization Note** The functions take $M=n/2$: `tPB M` $=t_{pb}(2M)$, `tOB M` $=t_{ob}(2M)$. The layouts of (28)-(30) and (33)-(34), which the paper gives without positions, are the ones that make $t_{pb}=t_1+t_2$ (splitting the periodic brick $(n,1)$) and Eq. (37) hold; checked numerically: $t_{pb}(2,4,6)=60,4752,319680$, $t_{ob}(2,4,6)=20,624,48960$, and (31), (32), (35), (36).
-- source:
--   arXiv:2211.09835v2, Lemma 3, Eqs. (15)-(16), p. 7; Lemma 4, Eqs. (28)-(30), Lemma 5, Eqs. (33)-(34), p. 9

import Mathlib
import Definitions.hex_56.hex_7b.Def_BrickworkShadows_LocalOp

/-!
# Two-copy trace objects `t_pb`, `t_ob` and the traces of Lemmas 4 and 5

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, Lemma 3, Eqs. (15), (16), p. 7;
Lemma 4, Eqs. (28)-(30), and Lemma 5, Eqs. (33)-(34), p. 9.

Every qubit carries two copies, `ℂ² ⊗ ℂ²`, with basis labels `Fin 2 × Fin 2` (first copy, second
copy). `flipT` is the flip `F` swapping the two copies of one qubit (Fig. 4); on a brick `(q, q')`,
`F_(2) = F ⊗ F` (`flip2`), and `1₄` is the identity on one qubit's two copies. Operators on two
copies of `N` qubits are matrices indexed by `Fin N → Fin 2 × Fin 2`, built with `localOp`
(identity on every site not listed).

All objects are stated for `n = 2M` qubits and take `M`:
* `tPB M = t_pb(2M) = Tr[(1 + F_(2))^{⊗M} D_(2)(4F_(2) − 1)^{⊗M} D_(2)^{−1}]` (Eq. (15)): the first
  factor on the aligned pairs `(2j, 2j+1)`, the second on the shifted pairs `(2j+1, 2j+2 mod 2M)`
  (conjugation by the cyclic shift `D_(2)` moves the aligned pairs to the shifted ones; the factor
  is symmetric in the two qubits of a pair, so the direction of the shift does not matter).
* `tOB M = t_ob(2M) = Tr[(1 + F_(2))^{⊗M} {1₄ ⊗ (4F_(2) − 1)^{⊗(M−1)} ⊗ 1₄}]` (Eq. (16)): the
  second factor on the open shifted pairs `(2j+1, 2j+2)`, `j < M − 1`, identity on qubits `0` and
  `2M − 1`.
* Lemma 4 (Eqs. (28)-(30)): `t_k(2M) = Tr[X_k · (4F_(2) − 1)^{⊗M}]`, the second factor on the
  aligned pairs and `X_k = A ⊗ (1 + F_(2))^{⊗(M−1)} ⊗ B` with `A` on qubit `0`, the bricks on
  `(2j+1, 2j+2)`, `j < M − 1`, and `B` on qubit `2M − 1`; `(A, B) = (1, 1)`, `(F, F)`, `(1, F)` for
  `k = 1, 2, 3`.
* Lemma 5 (Eqs. (33)-(34)), on two copies of `2M − 1` qubits:
  `t_k(2M) = Tr[{A ⊗ (1 + F_(2))^{⊗(M−1)}} {(4F_(2) − 1)^{⊗(M−1)} ⊗ 1₄}]`, with `A` on qubit `0`
  and the `(1 + F_(2))` bricks on `(2j+1, 2j+2)`, the `(4F_(2) − 1)` bricks on `(2j, 2j+1)`,
  `j < M − 1`, and `1₄` on qubit `2M − 2`; `A = 1₄` for `k = 1`, `A = F` for `k = 2`.
  This layout is the one produced in Eq. (37) by tracing out qubit 1 of the first brick of
  `t_ob(n)`.
-/

open scoped Kronecker

namespace BrickworkShadows

/-- Two copies of one qubit. -/
abbrev Two := Fin 2 × Fin 2

/-- The flip `F` swapping the two copies of one qubit: `F|x, y⟩ = |y, x⟩`. -/
def flipT : Matrix Two Two ℂ := fun a b => if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0

/-- `F_(2) = F ⊗ F` on the two copies of a brick (two qubits). -/
def flip2 : Matrix (Two × Two) (Two × Two) ℂ := flipT ⊗ₖ flipT

/-- `(1 + F_(2))^{⊗M}` on the aligned pairs `(2j, 2j+1)` of `2M` qubits (two copies). -/
def firstLayerSym (M : ℕ) : Matrix (Fin (2 * M) → Two) (Fin (2 * M) → Two) ℂ :=
  localOp (alignLo M) (alignHi M) Fin.elim0 (fun _ => 1 + flip2) Fin.elim0

/-- `t_pb(2M)`, Eq. (15). -/
def tPB (M : ℕ) : ℂ :=
  (firstLayerSym M *
    localOp (shiftLo M) (shiftHi M) Fin.elim0 (fun _ => 4 • flip2 - 1) Fin.elim0).trace

/-- `t_ob(2M)`, Eq. (16). -/
def tOB (M : ℕ) : ℂ :=
  (firstLayerSym M *
    localOp (openLo M) (openHi M) Fin.elim0 (fun _ => 4 • flip2 - 1) Fin.elim0).trace

/-- The edge sites `0` and `2M − 1`. -/
def edgeSites (M : ℕ) [NeZero M] : Fin 2 → Fin (2 * M) := ![firstQ M, lastQ M]

/-- Lemma 4's trace `Tr[(A ⊗ (1 + F_(2))^{⊗(M−1)} ⊗ B) (4F_(2) − 1)^{⊗M}]` on `2M` qubits. -/
def lem4Trace (M : ℕ) [NeZero M] (A B : Matrix Two Two ℂ) : ℂ :=
  (localOp (openLo M) (openHi M) (edgeSites M) (fun _ => 1 + flip2) ![A, B] *
    localOp (alignLo M) (alignHi M) Fin.elim0 (fun _ => 4 • flip2 - 1) Fin.elim0).trace

/-- `t₁(2M)` of Lemma 4, Eq. (28). -/
def lem4t1 (M : ℕ) [NeZero M] : ℂ := lem4Trace M 1 1

/-- `t₂(2M)` of Lemma 4, Eq. (29). -/
def lem4t2 (M : ℕ) [NeZero M] : ℂ := lem4Trace M flipT flipT

/-- `t₃(2M)` of Lemma 4, Eq. (30). -/
def lem4t3 (M : ℕ) [NeZero M] : ℂ := lem4Trace M 1 flipT

/-- Lower site `2j + 1` of the `j`-th `(1 + F_(2))` brick on `2M − 1` qubits (Lemma 5). -/
def lem5SymLo (M : ℕ) (j : Fin (M - 1)) : Fin (2 * M - 1) := ⟨2 * j.val + 1, by omega⟩

/-- Upper site `2j + 2` of the `j`-th `(1 + F_(2))` brick on `2M − 1` qubits (Lemma 5). -/
def lem5SymHi (M : ℕ) (j : Fin (M - 1)) : Fin (2 * M - 1) := ⟨2 * j.val + 2, by omega⟩

/-- Lower site `2j` of the `j`-th `(4F_(2) − 1)` brick on `2M − 1` qubits (Lemma 5). -/
def lem5TwLo (M : ℕ) (j : Fin (M - 1)) : Fin (2 * M - 1) := ⟨2 * j.val, by omega⟩

/-- Upper site `2j + 1` of the `j`-th `(4F_(2) − 1)` brick on `2M − 1` qubits (Lemma 5). -/
def lem5TwHi (M : ℕ) (j : Fin (M - 1)) : Fin (2 * M - 1) := ⟨2 * j.val + 1, by omega⟩

/-- Lemma 5's trace `Tr[{A ⊗ (1 + F_(2))^{⊗(M−1)}} {(4F_(2) − 1)^{⊗(M−1)} ⊗ 1₄}]` on `2M − 1`
qubits (`A` on site `0`, `1₄` on site `2M − 2`). -/
def lem5Trace (M : ℕ) [NeZero M] (A : Matrix Two Two ℂ) : ℂ :=
  (localOp (lem5SymLo M) (lem5SymHi M)
      ![(⟨0, by have := NeZero.pos M; omega⟩ : Fin (2 * M - 1))] (fun _ => 1 + flip2) ![A] *
    localOp (lem5TwLo M) (lem5TwHi M)
      ![(⟨2 * M - 2, by have := NeZero.pos M; omega⟩ : Fin (2 * M - 1))]
      (fun _ => 4 • flip2 - 1) ![(1 : Matrix Two Two ℂ)]).trace

/-- `t₁(2M)` of Lemma 5, Eq. (33). -/
def lem5t1 (M : ℕ) [NeZero M] : ℂ := lem5Trace M 1

/-- `t₂(2M)` of Lemma 5, Eq. (34). -/
def lem5t2 (M : ℕ) [NeZero M] : ℂ := lem5Trace M flipT

end BrickworkShadows


