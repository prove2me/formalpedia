-- Prove2me | Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
-- name    : ZeroCapacityChannels_QA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:51.197912+00:00
-- url     : https://prove2.me/theorems/19252d68-b377-5cdb-8e1e-8052f6d53924
-- title:
--   Symmetric-side-channel assisted capacity $Q_A(\mathcal N)$
-- statement:
--   The **assisted capacity** (p. 5, ref 17) allows free use of symmetric channels alongside $\mathcal N$. The paper writes $Q_A(\mathcal N)=Q(\mathcal N\times A)$, with $A$ "a symmetric channel of unbounded dimension (the strongest such channel)". Here
--   $$Q_A(\mathcal N)=\sup\{\,Q(\mathcal N\otimes\mathcal S)\;:\;\mathcal S\text{ a finite-dimensional symmetric channel}\,\}.$$
--
--   **Formalization Note** The supremum ranges over symmetric channels $\mathcal S$ with input $\mathbb C^m$ and output $\mathbb C^n$, for all $m,n$. It is taken in `EReal`, so it is the true least upper bound with no boundedness side condition. Reading the unbounded-dimensional $A$ as this supremum is declared in every theorem that uses $Q_A$.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, p. 5 (PDF 5)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, p. 5
(PDF 5): "an 'assisted capacity' was recently introduced (17) where one allows the free use of
arbitrary symmetric channels to assist quantum communication over a given channel. Letting `A`
denote a symmetric channel of unbounded dimension (the strongest such channel), the assisted
capacity `Q_A(N)` of a quantum channel `N` satisfies (17) `Q_A(N) = Q(N × A) = Q^(1)(N × A)`."
-/

namespace ZeroCapacityChannels

/-- The symmetric-side-channel assisted capacity `Q_A(N)` (p. 5): the supremum, over all
finite-dimensional symmetric channels `S` (input `Fin m`, output `Fin n`, any `m, n`), of the
quantum capacity `Q(N ⊗ S)`. The paper's `A` is "a symmetric channel of unbounded dimension (the
strongest such channel)", so `Q(N × A)` is this supremum. Valued in `EReal`, so the supremum is
the true least upper bound whether or not the family is bounded. -/
noncomputable def QA {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : EReal :=
  ⨆ (m : ℕ) (n : ℕ) (S : WildeQIT.QChannel (Fin m) (Fin n)) (_ : IsSymmetricChannel S),
    ((Q (tensorChannel N S) : ℝ) : EReal)

end ZeroCapacityChannels


