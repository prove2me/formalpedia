-- Prove2me | Definitions.hex_e6.hex_a3.Def_LinTimeQEC_Concat
-- name    : LinTimeQEC_Concat
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:28.530833+00:00
-- url     : https://prove2.me/theorems/e6a3de8f-88cb-59f8-80fe-3d263cb64007
-- title:
--   The concatenated family Q_k of Section 4.3
-- statement:
--   Let $R=1+1/r^{(2)}-1/(r^{(1)}r^{(2)})$ (Eq. (27)) and $\Delta=\min(\delta^{(1)}R/r^{(1)},\,\delta^{(2)}(1-R),\,\delta_0)$ (Eqs. (30), (38)).
--
--   **Concatenation step.** $Q$ ($=Q_k$) is the concatenation of $R_1$ ($=R^{(1)}_k$), $Q_p$ ($=Q_{k-1}$) and $R_2$ ($=R^{(2)}_k$) if the qubits of $R_1,Q_p,R_2$ embed injectively into those of $Q$ such that the check qubits of $R_1$ ($A_k$) are exactly the message qubits of $Q_p$, all qubits of $Q_p$ ($A_k\cup B_k$) are exactly the message qubits of $R_2$, the message qubits of $R_1$ ($M_k$) avoid $R_2$'s block, the blocks of $R_1$ and $R_2$ cover $Q$, the message qubits of $Q$ are those of $R_1$, the X-check (Z-check) qubits of $Q$ are the union of those of the three codes, and $Q$'s encoder runs the encoders of $R_1$, $Q_p$, $R_2$ in this order.
--
--   **The family.** $r^{(1)},r^{(2)}\in(0,1)$ with $R>0$; $n_k=n_0\,(r^{(1)}/(1-r^{(1)}))^k$ are natural numbers; $Q_0$ is encoded by its circuit, has $n_0$ message qubits and block length $n_0/R$; for $k\ge1$, $R^{(1)}_k$ (encoded, $n_k$ message qubits, rate $r^{(1)}$), $R^{(2)}_k$ (encoded, rate $r^{(2)}$), and $Q_k$ is encoded by its circuit and is the concatenation of $R^{(1)}_k$, $Q_{k-1}$, $R^{(2)}_k$.
--
--   **Formalization Note** Section 4.3 presupposes that all sizes it names are integers; $n_k$ is a natural number satisfying the displayed real identity. The other sizes ($n_{k-1}$ check qubits of $R^{(1)}_k$, $n_{k-1}/R$ message qubits of $R^{(2)}_k$) follow from the rates and the concatenation. Error-reduction properties are separate hypotheses of the lemmas.
-- source:
--   arXiv:2603.04543v2, Section 4.3, pp. 16-17, Eqs. (27)-(28)

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_36.hex_f4.Def_LinTimeQEC_Code

set_option autoImplicit false

/-!
The concatenated family `(Q_k)` of Section 4.3 (Wills, Lin, Zhang, Hsieh, arXiv:2603.04543v2,
pp. 16–17, Eqs. (27)–(28)).
-/

namespace LinTimeQEC

/-- The rate `R = 1 + 1/r⁽²⁾ − 1/(r⁽¹⁾ r⁽²⁾)` of Eq. (27). -/
noncomputable def concatRate (r1 r2 : ℝ) : ℝ := 1 + 1 / r2 - 1 / (r1 * r2)

/-- The correctable fraction `Δ = min(δ⁽¹⁾ R / r⁽¹⁾, δ⁽²⁾ (1 − R), δ₀)` of Eqs. (30), (38). -/
noncomputable def concatFraction (r1 r2 δ1 δ2 δ0 : ℝ) : ℝ :=
  min (δ1 * concatRate r1 r2 / r1) (min (δ2 * (1 - concatRate r1 r2)) δ0)

/-- One concatenation step of Section 4.3 (pp. 16–17): the code `Q` (that is, `Q_k`) is
obtained by encoding its message qubits `M_k` into `R1` (`R⁽¹⁾_k`), whose check qubits `A_k`
are then encoded as the message of `Qp` (`Q_{k−1}`), producing checks `B_k`, after which
`A_k ∪ B_k` is encoded as the message of `R2` (`R⁽²⁾_k`), producing checks `C_k`.
The maps `ι1, ιQ, ι2` place the qubits of `R1`, `Qp`, `R2` among those of `Q`: the check
qubits of `R1` are exactly the message qubits of `Qp`; all qubits of `Qp` are exactly the
message qubits of `R2`; `M_k` is disjoint from `R2`'s block and the blocks cover `Q`. The
message, X-check and Z-check qubits of `Q` are those of `R1`, resp. the union of those of
the three codes, and `Q`'s encoder runs the three encoders in this order. -/
def IsConcatenation (Q R1 Qp R2 : EncodedCode) : Prop :=
  ∃ (ι1 : Fin R1.N → Fin Q.N) (ιQ : Fin Qp.N → Fin Q.N) (ι2 : Fin R2.N → Fin Q.N),
    Function.Injective ι1 ∧ Function.Injective ιQ ∧ Function.Injective ι2 ∧
    Set.range (ι1 ∘ R1.checkPos) = Set.range (ιQ ∘ Qp.mpos) ∧
    Set.range ιQ = Set.range (ι2 ∘ R2.mpos) ∧
    Disjoint (Set.range (ι1 ∘ R1.mpos)) (Set.range ι2) ∧
    Set.range ι1 ∪ Set.range ι2 = Set.univ ∧
    (∃ h : Q.K = R1.K, ∀ j, Q.mpos j = ι1 (R1.mpos (Fin.cast h j))) ∧
    Set.range Q.xpos =
      Set.range (ι1 ∘ R1.xpos) ∪ Set.range (ιQ ∘ Qp.xpos) ∪ Set.range (ι2 ∘ R2.xpos) ∧
    Set.range Q.zpos =
      Set.range (ι1 ∘ R1.zpos) ∪ Set.range (ιQ ∘ Qp.zpos) ∪ Set.range (ι2 ∘ R2.zpos) ∧
    Q.enc = Circuit.map ι1 R1.enc ++ Circuit.map ιQ Qp.enc ++ Circuit.map ι2 R2.enc

/-- The setting of Section 4.3 (pp. 16–17, Eqs. (27)–(28)): rates `r⁽¹⁾, r⁽²⁾ ∈ (0,1)` with
`R > 0`; `n_k = n₀ (r⁽¹⁾/(1 − r⁽¹⁾))^k` (natural numbers, as the construction presupposes);
`Q 0 = Q₀` is a code with `n₀` message qubits and rate `R`; for `k ≥ 1`, `R1 k` has `n_k`
message qubits and rate `r⁽¹⁾`, `R2 k` has rate `r⁽²⁾`, and `Q k` is the concatenation of
`R1 k`, `Q (k−1)`, `R2 k`. Every code is encoded by its circuit (`Q_k` is the code its
encoding circuit defines). The error-reduction properties are separate hypotheses. -/
def ConcatFamily (r1 r2 : ℝ) (n0 : ℕ) (n : ℕ → ℕ) (Q R1 R2 : ℕ → EncodedCode) : Prop :=
  0 < r1 ∧ r1 < 1 ∧ 0 < r2 ∧ r2 < 1 ∧ 0 < concatRate r1 r2 ∧
  (∀ k, (n k : ℝ) = n0 * (r1 / (1 - r1)) ^ k) ∧
  (Q 0).Encodes ∧ (Q 0).K = n0 ∧ ((Q 0).N : ℝ) = n0 / concatRate r1 r2 ∧
  ∀ k, 1 ≤ k →
    (R1 k).Encodes ∧ (R1 k).K = n k ∧ ((R1 k).K : ℝ) = r1 * (R1 k).N ∧
    (R2 k).Encodes ∧ ((R2 k).K : ℝ) = r2 * (R2 k).N ∧
    IsConcatenation (Q k) (R1 k) (Q (k - 1)) (R2 k) ∧ (Q k).Encodes

end LinTimeQEC


