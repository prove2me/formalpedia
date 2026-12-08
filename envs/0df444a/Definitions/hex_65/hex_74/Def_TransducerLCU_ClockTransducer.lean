-- Prove2me | Definitions.hex_65.hex_74.Def_TransducerLCU_ClockTransducer
-- name    : TransducerLCU_ClockTransducer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:08.883075+00:00
-- url     : https://prove2.me/theorems/6574b93e-c5a5-5800-8eab-3ed07297021a
-- title:
--   The clock transducer of Lemma 3.1 (Eq. (33)) and the select oracle $\sum_k|k\rangle\langle k|\otimes O_k$
-- statement:
--   For a circuit $V=G_LO_{L-1}G_{L-1}\cdots G_1O_0G_0$ on $H$, the clock register has states $0,\dots,L$ and
--   $$S=\sum_{k=0}^{L-1}|k+1\rangle\langle k|\otimes G_kO_{k-1}+|0\rangle\langle L|\otimes G_LO_{L-1}\qquad(O_{-1}=I)$$
--   (Eq. (33)). The public space is clock state $0$ and the private space is clock states $1,\dots,L$, so $S$ acts on $H\oplus(\mathbb C^L\otimes H)$. Its blocks (Eqs. (39)-(40)) are $D=0$, $E=[0,\dots,0,G_LO_{L-1}]$, $B=[G_0;0;\dots;0]$, and $T$ with the blocks $G_kO_{k-1}$ on the block subdiagonal. The select oracle is $\sum_{k=0}^{L-1}|k\rangle\langle k|\otimes O_k$ on $\mathbb C^L\otimes H$.
--
--   **Formalization Note** For $L=0$ (not used) the definition records $D=G_0$.
-- source:
--   arXiv:2609.40073v1, proof of Lemma 3.1, Eqs. (33), (39)-(41), p. 16

import Mathlib

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# The clock transducer of a circuit with `L` oracle calls (Lemma 3.1, Eqs. (33), (39)–(41))

arXiv:2609.40073v1, proof of Lemma 3.1, Eqs. (33), (39)–(41), p. 16.

For a circuit `V = G_L O_{L−1} G_{L−1} ⋯ G_1 O_0 G_0` on a space `H`, the clock register has states
`0, …, L`, and

  `S = Σ_{k=0}^{L−1} |k+1⟩⟨k| ⊗ G_k O_{k−1} + |0⟩⟨L| ⊗ G_L O_{L−1}`   (Eq. (33), `O_{−1} = I`).

The public space is clock state `0` (a copy of `H`); the private space is clock states `1, …, L`,
indexed here by `p : Fin L` (clock state `p + 1`), so `S` acts on `H ⊕ (Fin L × H)`. Its blocks are
(Eqs. (39)–(40)):

* `D = 0` (for `L ≥ 1`; for `L = 0` the clock has one state and `S = G_0`, recorded as `D = G_0`);
* `E = [0, …, 0, G_L O_{L−1}]`: from clock `L` (`p = L − 1`) to clock `0`;
* `B = [G_0; 0; …; 0]`: from clock `0` to clock `1` (`p = 0`);
* `T`: from clock `p' + 1` to clock `p' + 2` with `G_{p'+1} O_{p'}` (lower block-subdiagonal).

The select oracle of the `O_k` is `Σ_{k=0}^{L−1} |k⟩⟨k| ⊗ O_k` on `Fin L × H` (`selectOp`); the
factorization (41) is `S = (shift ⊗ I)(Σ_k |k⟩⟨k| ⊗ G_k)(I ⊕ Σ_k |k⟩⟨k| ⊗ O_k)`.
-/

variable {H : Type} [Fintype H] [DecidableEq H] {L : ℕ}

/-- Public–public block `D` of the clock transducer: `0` for `L ≥ 1`, `G_0` for `L = 0`. -/
def clockD (G : Fin (L + 1) → Matrix H H ℂ) : Matrix H H ℂ :=
  if L = 0 then G 0 else 0

/-- Private-to-public block `E = [0, …, 0, G_L O_{L−1}]` (Eq. (39)–(40)). -/
def clockE (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) :
    Matrix H (Fin L × H) ℂ :=
  fun h q => if q.1.val + 1 = L then (G (Fin.last L) * O q.1) h q.2 else 0

/-- Public-to-private block `B = [G_0; 0; …; 0]` (Eq. (39)–(40)). -/
def clockB (G : Fin (L + 1) → Matrix H H ℂ) : Matrix (Fin L × H) H ℂ :=
  fun p h => if p.1.val = 0 then G 0 p.2 h else 0

/-- Private–private block `T` (Eq. (40)): from clock `p' + 1` to clock `p' + 2` with
`G_{p'+1} O_{p'}`. -/
def clockT (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) :
    Matrix (Fin L × H) (Fin L × H) ℂ :=
  fun p q => if p.1.val = q.1.val + 1 then (G q.1.succ * O q.1) p.2 q.2 else 0

/-- The clock transducer `S = [D, E; B, T]` of Eq. (33) on `H ⊕ (Fin L × H)`. -/
def clockTransducer (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) :
    Matrix (H ⊕ (Fin L × H)) (H ⊕ (Fin L × H)) ℂ :=
  Matrix.fromBlocks (clockD G) (clockE G O) (clockB G) (clockT G O)

/-- The select oracle `Σ_{k=0}^{L−1} |k⟩⟨k| ⊗ O_k` on `Fin L × H`. -/
def selectOp (O : Fin L → Matrix H H ℂ) : Matrix (Fin L × H) (Fin L × H) ℂ :=
  fun p q => if p.1 = q.1 then O p.1 p.2 q.2 else 0

end TransducerLCU


