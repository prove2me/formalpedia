-- Prove2me | Definitions.hex_8b.hex_e1.Def_ZSZLPCodes_FiveBlock
-- name    : ZSZLPCodes_FiveBlock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:40.776804+00:00
-- url     : https://prove2.me/theorems/8be124e7-6f8e-54ba-b84e-6b10b6df229b
-- title:
--   The five-block CSS code (1): $H_X$ and $H_Z$ from four $\ell\times\ell$ binary matrices
-- statement:
--   For $\ell\times\ell$ binary matrices $A,B,C,D$ (indexed by a finite set of size $\ell$), the five-block code of eq. (1) has
--   $$H_X=\begin{pmatrix}A&0&B&0&C^{T}\\0&A&0&B&D^{T}\end{pmatrix},\qquad H_Z=\begin{pmatrix}C&D&0&0&A^{T}\\0&0&C&D&B^{T}\end{pmatrix},$$
--   acting on $n=5\ell$ data qubits in blocks $Q_1,\dots,Q_5$ with $2\ell$ $X$-checks and $2\ell$ $Z$-checks. Rows are indexed by (check block, position) and columns by (data block, position).
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 2.1, eqs. (1a)–(1b), p. 9

import Mathlib

open Matrix

namespace ZSZLPCodes

/-!
# The five-block CSS code (1)

arXiv:2607.27644v1, Section 2.1, eqs. (1a)–(1b) (p. 9).

For `ℓ × ℓ` binary matrices `A, B, C, D` (indexed by any finite type `ι` with `|ι| = ℓ`):

    H_X = ( A 0 B 0 Cᵀ )        H_Z = ( C D 0 0 Aᵀ )
          ( 0 A 0 B Dᵀ ),             ( 0 0 C D Bᵀ ).

Rows are indexed by `Fin 2 × ι` (check-row block `C^X_1, C^X_2`, resp. `C^Z_1, C^Z_2`, then the
position inside the block) and columns by `Fin 5 × ι` (data block `Q1, …, Q5` as `0, …, 4`).
-/

variable {ι : Type*}

/-- `H_X` of the five-block code (1a): block `(i, j)` is the `(i, j)` entry of
`[[A, 0, B, 0, Cᵀ], [0, A, 0, B, Dᵀ]]`. -/
def fiveBlockHX (A B C D : Matrix ι ι (ZMod 2)) : Matrix (Fin 2 × ι) (Fin 5 × ι) (ZMod 2) :=
  fun r c => (![![A, 0, B, 0, Cᵀ], ![0, A, 0, B, Dᵀ]] r.1 c.1) r.2 c.2

/-- `H_Z` of the five-block code (1b): block `(i, j)` is the `(i, j)` entry of
`[[C, D, 0, 0, Aᵀ], [0, 0, C, D, Bᵀ]]`. -/
def fiveBlockHZ (A B C D : Matrix ι ι (ZMod 2)) : Matrix (Fin 2 × ι) (Fin 5 × ι) (ZMod 2) :=
  fun r c => (![![C, D, 0, 0, Aᵀ], ![0, 0, C, D, Bᵀ]] r.1 c.1) r.2 c.2

end ZSZLPCodes


