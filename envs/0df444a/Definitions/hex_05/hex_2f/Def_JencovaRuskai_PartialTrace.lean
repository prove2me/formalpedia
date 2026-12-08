-- Prove2me | Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
-- name    : JencovaRuskai_PartialTrace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:02.367736+00:00
-- url     : https://prove2.me/theorems/052f9526-f125-5f58-a80d-50fb8ffc329c
-- title:
--   Tripartite partial traces $\operatorname{Tr}_3$, $\operatorname{Tr}_2$ and the regroupings of $\mathcal H_1\otimes\mathcal H_2\otimes\mathcal H_3$
-- statement:
--   Bipartite operators on $\mathcal H_1\otimes\mathcal H_2$ are matrices indexed by $m\times n$ (Kronecker convention); $\operatorname{Tr}_1$, $\operatorname{Tr}_2$ are the published `WildeQIT.partialTraceLeft`, `WildeQIT.partialTraceRight`. Tripartite operators on $\mathcal H_1\otimes\mathcal H_2\otimes\mathcal H_3$ are indexed by $m\times(n\times k)$, so `partialTraceLeft` is $\operatorname{Tr}_1$ ($A_{23}=\operatorname{Tr}_1A_{123}$). This module adds
--
--   * the regrouping of $A_{123}$ as an operator on $(\mathcal H_1\otimes\mathcal H_2)\otimes\mathcal H_3$ and $\operatorname{Tr}_3$: $A_{12}=\operatorname{Tr}_3A_{123}$;
--   * the regrouping on $(\mathcal H_1\otimes\mathcal H_3)\otimes\mathcal H_2$ and $\operatorname{Tr}_2$: $A_{13}=\operatorname{Tr}_2A_{123}$;
--   * $X_{12}\otimes I_3$;
--   * the reordering $A_{123}\mapsto A_{132}$ (exchange of $\mathcal H_2$ and $\mathcal H_3$).
--
--   The paper's subscripts name the systems that remain.
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Sections 2.3, 4, pp. 9-11, 17-21

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

set_option autoImplicit false

/-!
# Tripartite partial traces and tensor conventions

Jenčová and Ruskai, arXiv:0903.2895v4, Sections 2.3 and 4 (pp. 9-11, 17-18, 21).

Conventions. A bipartite space `H_1 ⊗ H_2` is indexed by `m × n` (Mathlib's Kronecker
convention: `(A ⊗ₖ B) (i, j) (i', j') = A i i' * B j j'`). The bipartite partial traces are the
published `WildeQIT.partialTraceLeft` (`Tr_1`, traces out the first factor) and
`WildeQIT.partialTraceRight` (`Tr_2`, traces out the second factor). A tripartite space
`H_1 ⊗ H_2 ⊗ H_3` is indexed by `m × (n × k)`; then `WildeQIT.partialTraceLeft` is `Tr_1`
(`A_23 = Tr_1 A_123`). The paper's subscripts name the systems that REMAIN:
`A_2 = Tr_1 A_12`, `A_12 = Tr_3 A_123`, `A_23 = Tr_1 A_123`, `A_13 = Tr_2 A_123`.
-/

noncomputable section

namespace JencovaRuskai

open Matrix
open scoped Kronecker

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

/-- `A_123` regarded as a bipartite matrix on `(H_1 ⊗ H_2) ⊗ H_3` (the bipartition (12)|(3)). -/
def assoc12 (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) :
    Matrix ((m × n) × k) ((m × n) × k) ℂ :=
  Matrix.reindex (Equiv.prodAssoc m n k).symm (Equiv.prodAssoc m n k).symm A

/-- `Tr_3` on `H_1 ⊗ H_2 ⊗ H_3`: `A_12 = Tr_3 A_123`, i.e. `Tr_3` of the bipartition (12)|(3);
entries `(A_12)_{(i,j),(i',j')} = Σ_l A_{(i,(j,l)),(i',(j',l))}`. -/
def ptr3 (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) : Matrix (m × n) (m × n) ℂ :=
  WildeQIT.partialTraceRight (assoc12 A)

/-- The regrouping `H_1 ⊗ H_2 ⊗ H_3 ≅ (H_1 ⊗ H_3) ⊗ H_2` (the bipartition (13)|(2)). -/
def assoc13 (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) :
    Matrix ((m × k) × n) ((m × k) × n) ℂ :=
  Matrix.reindex
    (((Equiv.prodCongr (Equiv.refl m) (Equiv.prodComm n k)).trans (Equiv.prodAssoc m k n).symm))
    (((Equiv.prodCongr (Equiv.refl m) (Equiv.prodComm n k)).trans (Equiv.prodAssoc m k n).symm))
    A

/-- `Tr_2` on `H_1 ⊗ H_2 ⊗ H_3`, leaving `H_1 ⊗ H_3` (indexed by `m × k`): `A_13 = Tr_2 A_123`;
entries `(A_13)_{(i,l),(i',l')} = Σ_j A_{(i,(j,l)),(i',(j,l'))}`. -/
def ptrMid (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) : Matrix (m × k) (m × k) ℂ :=
  WildeQIT.partialTraceRight (assoc13 A)

variable [DecidableEq k]

/-- `X_12 ⊗ I_3` on `H_1 ⊗ H_2 ⊗ H_3` (indexed by `m × (n × k)`). -/
def tensorId3 (X : Matrix (m × n) (m × n) ℂ) : Matrix (m × (n × k)) (m × (n × k)) ℂ :=
  Matrix.reindex (Equiv.prodAssoc m n k) (Equiv.prodAssoc m n k) (X ⊗ₖ (1 : Matrix k k ℂ))

/-- The reordering `A_123 ↦ A_132` (exchange of the second and third factors), used for
Eq. (69), where the roles of `H_2` and `H_3` are exchanged as in Eqs. (68a)-(68b). -/
def swap23 (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) : Matrix (m × (k × n)) (m × (k × n)) ℂ :=
  Matrix.reindex (Equiv.prodCongr (Equiv.refl m) (Equiv.prodComm n k))
    (Equiv.prodCongr (Equiv.refl m) (Equiv.prodComm n k)) A

end JencovaRuskai


