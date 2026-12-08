-- Prove2me | Definitions.hex_d0.hex_32.Def_NLTMGauged_Prop23Setup
-- name    : NLTMGauged_Prop23Setup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:09.806682+00:00
-- url     : https://prove2.me/theorems/d03214f7-2327-5208-9531-e9f9ef66a261
-- title:
--   Set-up of Proposition 23: H ⊗ I_A, pulled-back terms, light-cone regions A_i and t_m (Eqs. (181)-(183))
-- statement:
--   For a circuit $U$ on qubits $\{0,\dots,M-1\}$ and an injective choice `keep` of retained qubits: `extendOp keep H` $=H\otimes I_A$ ($A$ the other qubits); `pulledTerm U keep h` $=U^\dagger(h\otimes I_A)U$; `coneRegion U keep h` $=A_i$, the backward light cone under $U$ of the retained image of $\mathrm{supp}\,h$; and $t_m=\lceil(\sqrt m/2)\ln8\rceil$ (Eq. (183)).
--
--   **Formalization Note** none.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Appendix C.3, Eqs. (181)-(183), pp. 33-34

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit
import Definitions.hex_6f.hex_33.Def_NLTMGauged_EmbeddedHam

/-!
# The set-up of Proposition 23 (Eqs. (181)-(183))

arXiv:2609.40220v1, Appendix C.3, pp. 33-34 (PDF 35-36).

A pure qubit stabilizer seed `|S⟩` on `M` qubits (`Fin M`), a circuit `U` of one- and two-qubit
gates, the `2n` retained qubits `keep : Fin n × Fin 2 ↪ Fin M`, `ρ = Tr_A(U|S⟩⟨S|U†)`.

* `extendOp keep H = H ⊗ I_A` on the `M` qubits;
* `pulledTerm U keep h = U†(h ⊗ I_A)U`, and `H' = U†(H_n ⊗ I_A)U = Σ_t pulledTerm (term t)`;
* `coneRegion U keep h = A_i`: the backward light cone under `U` of the (kept image of the)
  support of the term `h`;
* `tm m = t_m = ⌈(√m / 2) ln 8⌉` (Eq. (183)).
-/

open Matrix

namespace NLTMGauged

open scoped Classical in
/-- `H ⊗ I_A`: `H` acting on the kept qubits `keep i`, the identity on the other qubits. -/
noncomputable def extendOp {Q V : Type} [Fintype Q] [Fintype V] (keep : Q ↪ V)
    (H : QOp Q) : QOp V :=
  Matrix.of fun x y =>
    if ∀ v, v ∉ Set.range keep → x v = y v then H (fun i => x (keep i)) (fun i => y (keep i))
    else 0

/-- `U†(h ⊗ I_A)U` for a circuit `U` on the qubits `Fin M`. -/
noncomputable def pulledTerm {Q : Type} [Fintype Q] {M : ℕ} (U : Circuit (fun _ : Fin M => 2))
    (keep : Q ↪ Fin M) (h : QOp Q) : QOp (Fin M) :=
  (Circuit.op U)ᴴ * extendOp keep h * Circuit.op U

/-- `A_i`: the backward light cone under `U` of the kept image of `supp h`. -/
noncomputable def coneRegion {Q : Type} [Fintype Q] [DecidableEq Q] {M : ℕ}
    (U : Circuit (fun _ : Fin M => 2)) (keep : Q ↪ Fin M) (h : QOp Q) : Finset (Fin M) :=
  Circuit.lightCone U ((opSupport (d := fun _ : Q => 2) h).map keep)

/-- `t_m = ⌈(√m / 2) ln 8⌉` (Eq. (183)). -/
noncomputable def tm (m : ℕ) : ℕ :=
  ⌈Real.sqrt m / 2 * Real.log 8⌉₊

end NLTMGauged


