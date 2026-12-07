-- Prove2me | Definitions.hex_94.hex_1c.Def_WalkingCat_Fig8Circuits
-- name    : WalkingCat_Fig8Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:30.098484+00:00
-- url     : https://prove2.me/theorems/941c5261-e4b3-563e-9e8a-6d31982b5c6d
-- title:
--   The circuits of Fig. 8(a)–(d): measurement-based $T^\dagger$, $T$ and double $T$ gates
-- statement:
--   The four circuits of Fig. 8 of the paper, each given by its branch maps: the composition, in the figure's left-to-right order, of the measurement projectors selected by the outcomes and of the Clifford gates (a gate joined to a measurement by a thick line is applied exactly when that measurement's outcome is non-trivial, i.e. eigenvalue $-1$).
--
--   1. **Fig. 8(a)**, wires $(a,q)$, ancilla $a$ prepared in $|H\rangle$: measure $Y_a\otimes Z_q$ (outcome $m_1$); if $m_1$ is non-trivial apply $Z_a\otimes S_q$; measure $X_a$ (outcome $m_2$); if $m_2$ is non-trivial apply $Z_a\otimes Z_q$.
--   2. **Fig. 8(b)**: as (a), with $S_q$ applied unconditionally after the $X_a$ measurement.
--   3. **Fig. 8(c)**, wires $(h_1,h_2,q_1,q_2)$, $h_1,h_2$ prepared in $|H\rangle$: apply $S$ to $q_1$ and $q_2$; measure $Y_{h_2}\otimes Z_{q_1}$ ($m_1$), conditioned $Z_{h_2}\otimes S_{q_1}$; measure $Y_{h_1}\otimes Z_{q_2}$ ($m_2$), conditioned $Z_{h_1}\otimes S_{q_2}$; destructive measurement DMX of $X_{h_1}$ ($m_3$) and $X_{h_2}$ ($m_4$); conditioned on $m_3$ apply $Z_{h_1}\otimes Z_{q_2}$, conditioned on $m_4$ apply $Z_{h_2}\otimes Z_{q_1}$.
--   4. **Fig. 8(d)**, same wires: apply $S$ to $q_1$ and $q_2$; measure the observable $-Y_{h_2}\otimes Z_{q_1}$ ($m_1$), conditioned $X_{h_2}\otimes S_{q_1}$; measure $-Y_{h_1}\otimes Z_{q_2}$ ($m_2$), conditioned $X_{h_1}\otimes S_{q_2}$; destructive measurement DMZ of $Z_{h_1}$ ($m_3$) and $Z_{h_2}$ ($m_4$); conditioned on $m_3$ apply $X_{h_1}\otimes Z_{q_2}$, conditioned on $m_4$ apply $X_{h_2}\otimes Z_{q_1}$.
--
--   These circuits consume H states to apply $T^\dagger$, $T$ and $T\otimes T$ using only Pauli measurements and Clifford corrections; they are the subject of Propositions 1–3.
--
--   **Formalization Note** The four-wire space is indexed as $((h_1,h_2),(q_1,q_2))$ and operators on it are Kronecker products in that order. Outcomes are booleans, `true` being the non-trivial outcome. The two DMX (resp. DMZ) measurements commute and are applied one after the other.
-- source:
--   arXiv:2604.19481v1, Fig. 8(a)-(d) and caption, p. 21; Sec. VII D, p. 20

import Mathlib
import Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates

/-!
The four circuits of Fig. 8 of Tripier et al., arXiv:2604.19481v1, p. 21, as branch maps.
Each circuit is the product, right to left in time order, of the measurement projectors and the
conditioned Clifford gates of the figure; a measurement outcome `true` is the non-trivial outcome
(eigenvalue `-1`), on which the Clifford gates joined to it by a thick line are applied.
-/

namespace WalkingCat

open Matrix
open scoped Kronecker

/-- A tensor product of four single-qubit operators on the wires `(h₁, h₂, q₁, q₂)` of
Fig. 8(c)-(d), indexed as `((h₁, h₂), (q₁, q₂))`. -/
noncomputable def op4 (h₁ h₂ q₁ q₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (h₁ ⊗ₖ h₂) ⊗ₖ (q₁ ⊗ₖ q₂)

/-- Fig. 8(a), wires `(anc, q)`, `anc` prepared in `|H⟩`: measure `Y_anc ⊗ Z_q` (outcome `m₁`);
if non-trivial apply `Z_anc ⊗ S_q`; measure `X_anc` (outcome `m₂`); if non-trivial apply
`Z_anc ⊗ Z_q`. -/
noncomputable def circuitA : Bool × Bool → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun m => ifNontrivial m.2 (pauliZ ⊗ₖ pauliZ) * measProj (pauliX ⊗ₖ 1) m.2 *
    ifNontrivial m.1 (pauliZ ⊗ₖ gateS) * measProj (pauliY ⊗ₖ pauliZ) m.1

/-- Fig. 8(b): as Fig. 8(a), with the gate `S_q` applied unconditionally after the `X_anc`
measurement and before the conditioned `Z_anc ⊗ Z_q`. -/
noncomputable def circuitB : Bool × Bool → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun m => ifNontrivial m.2 (pauliZ ⊗ₖ pauliZ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateS) *
    measProj (pauliX ⊗ₖ 1) m.2 * ifNontrivial m.1 (pauliZ ⊗ₖ gateS) *
    measProj (pauliY ⊗ₖ pauliZ) m.1

/-- Fig. 8(c), wires `(h₁, h₂, q₁, q₂)`, `h₁, h₂` prepared in `|H⟩`, outcomes `(m₁, m₂, m₃, m₄)`:
`S` on `q₁` and `q₂`; measure `Y_{h₂} ⊗ Z_{q₁}` (`m₁`), if non-trivial apply `Z_{h₂} ⊗ S_{q₁}`;
measure `Y_{h₁} ⊗ Z_{q₂}` (`m₂`), if non-trivial apply `Z_{h₁} ⊗ S_{q₂}`; destructive
measurement DMX: `X_{h₁}` (`m₃`) and `X_{h₂}` (`m₄`); if `m₃` is non-trivial apply
`Z_{h₁} ⊗ Z_{q₂}`, if `m₄` is non-trivial apply `Z_{h₂} ⊗ Z_{q₁}`. -/
noncomputable def circuitC : Bool × Bool × Bool × Bool →
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  fun m =>
    ifNontrivial m.2.2.2 (op4 1 pauliZ pauliZ 1) * ifNontrivial m.2.2.1 (op4 pauliZ 1 1 pauliZ) *
    measProj (op4 1 pauliX 1 1) m.2.2.2 * measProj (op4 pauliX 1 1 1) m.2.2.1 *
    ifNontrivial m.2.1 (op4 pauliZ 1 1 gateS) * measProj (op4 pauliY 1 1 pauliZ) m.2.1 *
    ifNontrivial m.1 (op4 1 pauliZ gateS 1) * measProj (op4 1 pauliY pauliZ 1) m.1 *
    op4 1 1 gateS gateS

/-- Fig. 8(d), same wires and outcomes: `S` on `q₁` and `q₂`; measure the observable
`-Y_{h₂} ⊗ Z_{q₁}` (`m₁`), if non-trivial apply `X_{h₂} ⊗ S_{q₁}`; measure `-Y_{h₁} ⊗ Z_{q₂}`
(`m₂`), if non-trivial apply `X_{h₁} ⊗ S_{q₂}`; destructive measurement DMZ: `Z_{h₁}` (`m₃`)
and `Z_{h₂}` (`m₄`); if `m₃` is non-trivial apply `X_{h₁} ⊗ Z_{q₂}`, if `m₄` is non-trivial
apply `X_{h₂} ⊗ Z_{q₁}`. -/
noncomputable def circuitD : Bool × Bool × Bool × Bool →
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  fun m =>
    ifNontrivial m.2.2.2 (op4 1 pauliX pauliZ 1) * ifNontrivial m.2.2.1 (op4 pauliX 1 1 pauliZ) *
    measProj (op4 1 pauliZ 1 1) m.2.2.2 * measProj (op4 pauliZ 1 1 1) m.2.2.1 *
    ifNontrivial m.2.1 (op4 pauliX 1 1 gateS) * measProj (-op4 pauliY 1 1 pauliZ) m.2.1 *
    ifNontrivial m.1 (op4 1 pauliX gateS 1) * measProj (-op4 1 pauliY pauliZ 1) m.1 *
    op4 1 1 gateS gateS

end WalkingCat


