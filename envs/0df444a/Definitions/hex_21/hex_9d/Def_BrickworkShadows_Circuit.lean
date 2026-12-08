-- Prove2me | Definitions.hex_21.hex_9d.Def_BrickworkShadows_Circuit
-- name    : BrickworkShadows_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:18.084476+00:00
-- url     : https://prove2.me/theorems/219d7a95-1666-5213-a57f-7fa5718cc979
-- title:
--   One round of a two-local Haar brickwork circuit with periodic or open boundary conditions
-- statement:
--   On $n=2M$ qubits, one round of a brickwork circuit consists of a first layer of $M$ two-qubit unitaries on the aligned pairs $(2j,2j+1)$ and a second layer, shifted by one position, on $(2j+1,2j+2\bmod 2M)$ (periodic) or on $(2j+1,2j+2)$, $j<M-1$ (open: the first and last qubits are untouched). The circuit unitary is $U=L_{\mathrm{shift}}L_{\mathrm{align}}$, the paper's $U=DU_2D^\dagger U_1$. All bricks are independent; `brickMeasure ν M` is the product of copies of a probability measure $\nu$ on $U(4)$, and the paper's Haar bricks are $\nu=$ `haarU4`, the published normalized Haar measure on $U(4)$.
--
--   **Formalization Note** In the open case the gate $g_2(M-1)$ is drawn but unused; an unused independent factor changes no expectation. A two-qubit gate is a unitary matrix indexed by (lower qubit, upper qubit) basis labels.
-- source:
--   arXiv:2211.09835v2, Sec. 3, p. 4; Fig. 1, p. 5; proof of Lemma 3, Eq. (20), p. 8

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_0b.hex_40.Def_BrickworkShadows_Pauli
import Definitions.hex_56.hex_7b.Def_BrickworkShadows_LocalOp

/-!
# One round of a two-local brickwork circuit, periodic or open boundary

Arienzo, Heinrich, Roth, Kliesch, arXiv:2211.09835v2, Sec. 3, p. 4, Fig. 1, p. 5, and the proof of
Lemma 3, p. 8 (`U = D U₂ D† U₁`).

`n = 2M` qubits. The first layer applies `M` independent two-qubit unitaries `g₁ j` to the aligned
pairs `(2j, 2j+1)`; the second layer applies `g₂ j` to the shifted pairs `(2j+1, 2j+2 mod 2M)`
(periodic) or, for open boundary conditions, to `(2j+1, 2j+2)` for `j < M − 1` only, leaving
qubits `0` and `2M − 1` (the paper's `1` and `n`) untouched; in the open case the gate `g₂ (M−1)`
is drawn but not used (an unused independent factor does not change any expectation).

The circuit unitary is `U = L_shift · L_align`, the paper's `U = D U₂ D† U₁` (Eq. (20)): applied to
a vector, the aligned layer acts first.

Bricks are independent and distributed according to a probability measure `ν` on `U(4)`
(two-qubit unitaries indexed by `Fin 2 × Fin 2`, the first factor being the lower qubit of the
pair). The paper's bricks are Haar random: `haarU4` is the published normalized Haar measure
`QAdvFew.PoQOracle.Supplement.haarU` on `U(4)`.
-/

open MeasureTheory

namespace BrickworkShadows

/-- Boundary conditions of the second layer. -/
inductive Boundary
  | periodic
  | openBC
  deriving DecidableEq

/-- Two-qubit unitaries `U(4)`, indexed by `(lower qubit, upper qubit)` basis labels. -/
abbrev U4 := Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ

/-- The normalized Haar measure on `U(4)` (published `haarU`). -/
noncomputable def haarU4 : Measure U4 := QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2)

instance : IsProbabilityMeasure haarU4 := by
  unfold haarU4; infer_instance

/-- The gates of one round: `(first layer, second layer)`, each indexed by the brick `j < M`. -/
abbrev Gates (M : ℕ) := (Fin M → U4) × (Fin M → U4)

/-- Independent bricks, each distributed according to `ν`. -/
noncomputable def brickMeasure (ν : Measure U4) (M : ℕ) : Measure (Gates M) :=
  (Measure.pi fun _ : Fin M => ν).prod (Measure.pi fun _ : Fin M => ν)

/-- The first (aligned) layer `L_align = ⊗_j g j` on the pairs `(2j, 2j+1)`. -/
noncomputable def alignedLayer (M : ℕ) (g : Fin M → U4) : Op (2 * M) :=
  localOp (alignLo M) (alignHi M) Fin.elim0 (fun j => ((g j : U4) : Matrix _ _ ℂ)) Fin.elim0

/-- The second (shifted) layer: periodic, `⊗_j g j` on `(2j+1, 2j+2 mod 2M)`; open, `⊗_{j<M−1} g j`
on `(2j+1, 2j+2)` and the identity on qubits `0` and `2M−1`. -/
noncomputable def shiftedLayer : Boundary → (M : ℕ) → (Fin M → U4) → Op (2 * M)
  | .periodic, M, g =>
      localOp (shiftLo M) (shiftHi M) Fin.elim0 (fun j => ((g j : U4) : Matrix _ _ ℂ)) Fin.elim0
  | .openBC, M, g =>
      localOp (openLo M) (openHi M) Fin.elim0
        (fun j => ((g ⟨j.val, by omega⟩ : U4) : Matrix _ _ ℂ)) Fin.elim0

/-- The brickwork unitary `U = L_shift · L_align` (the paper's `D U₂ D† U₁`). -/
noncomputable def circuit (β : Boundary) (M : ℕ) (ω : Gates M) : Op (2 * M) :=
  shiftedLayer β M ω.2 * alignedLayer M ω.1

end BrickworkShadows


