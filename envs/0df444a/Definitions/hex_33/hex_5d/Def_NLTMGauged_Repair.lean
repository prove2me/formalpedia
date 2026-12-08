-- Prove2me | Definitions.hex_33.hex_5d.Def_NLTMGauged_Repair
-- name    : NLTMGauged_Repair
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:05.570037+00:00
-- url     : https://prove2.me/theorems/335dea5e-95ac-5e86-97fe-fabd12946547
-- title:
--   The repair map R_F swapping |11⟩ ↔ |00⟩ on the sites of F (proof of Theorem 19)
-- statement:
--   For a set $F$ of sites, $R_F$ swaps $|11\rangle\leftrightarrow|00\rangle$ on the qubit pair of each site of $F$, fixes $|01\rangle$ and $|10\rangle$ there, and acts trivially on the other sites. It is the permutation matrix of the involution of qubit configurations that flips both bits of every pair in $F$ whose two bits are equal; hence $R_F^\dagger=R_F$ and $R_F^2=I$.
--
--   **Formalization Note** none beyond the permutation-matrix form.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Proof of Theorem 19, p. 31

import Mathlib
import Definitions.hex_6f.hex_33.Def_NLTMGauged_EmbeddedHam

/-!
# The repair map `R_F` (proof of Theorem 19)

arXiv:2609.40220v1, proof of Theorem 19, p. 31 (PDF 33).

For a set `F` of sites, `R_F` swaps `|11⟩ ↔ |00⟩` on the qubit pair of every site of `F`, fixes
`|01⟩` and `|10⟩` there, and acts trivially elsewhere (`R_F† = R_F`, `R_F² = I`). It is the
permutation matrix of the involution `repairConfig F` of qubit configurations.
-/

open Matrix

namespace NLTMGauged

open scoped Classical in
/-- On each site of `F` whose two qubits are equal (`00` or `11`), flip both; otherwise keep. -/
noncomputable def repairConfig {n : ℕ} (F : Finset (Fin n)) (x : Fin n × Fin 2 → Fin 2) :
    Fin n × Fin 2 → Fin 2 :=
  fun q => if q.1 ∈ F ∧ x (q.1, 0) = x (q.1, 1) then (if x q = 0 then 1 else 0) else x q

open scoped Classical in
/-- `R_F`: `|x⟩ ↦ |repairConfig F x⟩`. -/
noncomputable def repairOp {n : ℕ} (F : Finset (Fin n)) : PairOp n :=
  Matrix.of fun x y => if x = repairConfig F y then 1 else 0

end NLTMGauged


