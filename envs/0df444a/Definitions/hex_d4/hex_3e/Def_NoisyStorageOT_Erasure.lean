-- Prove2me | Definitions.hex_d4.hex_3e.Def_NoisyStorageOT_Erasure
-- name    : NoisyStorageOT_Erasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:08.797959+00:00
-- url     : https://prove2.me/theorems/d43e4930-78e7-54ae-b768-007519d31d13
-- title:
--   The qubit erasure channel $S_{erase}$ with rate $p$
-- statement:
--   The erasure channel with rate $p$ maps a qubit state $\rho$ to $(1-p)\rho\oplus p|e\rangle\langle e|$ on $\mathbb C^2\oplus\mathbb C|e\rangle$, with the erasure flag $|e\rangle$ orthogonal to the qubit. Extended linearly, it is $A\mapsto(1-p)A\oplus p\,\mathrm{Tr}(A)|e\rangle\langle e|$.
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. III.B, p. 7

import Mathlib
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84

/-!
# The erasure channel `S_erase`

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3, Sec. III.B, p. 7:
"For an erasure channel with rate `p_erase` it is simple to show that
`Δ(S_erase) = 1 − p_erase/2`."

The qubit erasure channel with rate `p` maps a qubit state to `(1 − p) ρ ⊕ p |e⟩⟨e|` on
`ℂ² ⊕ ℂ|e⟩` (the erasure flag `|e⟩` orthogonal to the qubit); extended linearly,
`A ↦ (1 − p) A ⊕ p Tr(A) |e⟩⟨e|`.
-/

open Matrix

namespace NoisyStorageOT

/-- The erasure channel with rate `p`: `A ↦ (1 − p) A ⊕ p Tr(A) |e⟩⟨e|` on `ℂ² ⊕ ℂ`. -/
noncomputable def erasure (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (((1 - p : ℝ) : ℂ) • A) 0 0 (((p : ℂ) * A.trace) • (1 : Matrix Unit Unit ℂ))

end NoisyStorageOT


