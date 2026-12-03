-- Prove2me | Definitions.hex_af.hex_06.Def_GL2QFT_Circuits_ShorCleanCompile
-- name    : GL2QFT_Circuits_ShorCleanCompile
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T22:18:08.498423+00:00
-- url     : https://prove2.me/theorems/af060b9a-21c8-5eeb-8369-6f18c98f71d5
-- title:
--   The explicit compute–copy–uncompute circuit of the coherent clean recovery
-- statement:
--   The explicit compute–copy–uncompute circuit used to assemble a coherent clean recovery from a work circuit $c$ on $w$ wires. The wires $0,\dots,m+W+w-1$ are split into an input register $[0,m)$, an answer register $[m,m+W)$ and a work register $[m+W,m+W+w)$.
--
--   - `cnotAt i j` is the single gate $\mathrm{CNOT}_{i\to j}$ (control $i$, target $j$) when $i,j<n$ and $i\ne j$, and the empty circuit otherwise.
--   - `copyLayer src dst len` is the layer $\mathrm{CNOT}_{src\to dst},\ \mathrm{CNOT}_{src+1\to dst+1},\dots,\mathrm{CNOT}_{src+len-1\to dst+len-1}$.
--   - `onWork c` relabels the wires of $c$ by $i\mapsto m+(W+i)$.
--   - `cleanCircuit m W c` is
--   $$\mathrm{copyLayer}(0,m+W,m)\;;\;\mathrm{onWork}(c)\;;\;\mathrm{copyLayer}(m+W,m,W)\;;\;\mathrm{onWork}(c^{-1})\;;\;\mathrm{copyLayer}(0,m+W,m),$$
--   where $c^{-1}=$ `circInv c` is the exact adjoint over $\{H,S,T,X,\mathrm{CNOT}\}$. In words: copy the input into the work register, compute, copy the first $W$ work bits into the answer register, uncompute, and clear the copied input.
-- source:
--   Auxiliary definition for the reduction of GL2QFT.Circuits.shorDlog_cleanRecovery_compile (coherent amplified Shor reduction of the Quantum Fourier transform toolbox mission; C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, Section 6.4.1). It is the standard Bennett compute-copy-uncompute construction written out as an explicit Clifford+T instruction list; it does not appear in the paper.

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery

set_option autoImplicit false

noncomputable section

open Classical

namespace ShorCleanCompile

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

/-- A single `CNOT` with control wire `i` and target wire `j` on `n` wires, or the empty circuit
when `i` or `j` is out of range or `i = j`. -/
def cnotAt {n : ℕ} (i j : ℕ) : List (Instr n) :=
  if h : i < n ∧ j < n ∧ i ≠ j then
    [Instr.cnot ⟨i, h.1⟩ ⟨j, h.2.1⟩ (fun e => h.2.2 (congrArg Fin.val e))]
  else []

/-- The `CNOT` layer copying the `len` wires starting at `src` onto the `len` wires starting at
`dst` (XOR into the target), in increasing order of the offset. -/
def copyLayer {n : ℕ} (src dst len : ℕ) : List (Instr n) :=
  (List.range len).flatMap fun i => cnotAt (src + i) (dst + i)

/-- A work circuit on `w` wires relabelled onto the last `w` of `m + (W + w)` wires. -/
def onWork {m W w : ℕ} (c : List (Instr w)) : List (Instr (m + (W + w))) :=
  mapCirc (shiftEmb m (W + w) (m + (W + w)) le_rfl) (mapCirc (shiftEmb W w (W + w) le_rfl) c)

/-- The compute–copy–uncompute circuit on `m + (W + w)` wires (input `[0, m)`, answer
`[m, m + W)`, work `[m + W, m + W + w)`): copy the input into the work register, run `c` on the
work register, copy the first `W` work wires into the answer register, run the exact adjoint
`circInv c` on the work register, and copy the input into the work register again. -/
def cleanCircuit {w : ℕ} (m W : ℕ) (c : List (Instr w)) : List (Instr (m + (W + w))) :=
  copyLayer 0 (m + W) m ++ onWork c ++ copyLayer (m + W) m W ++ onWork (circInv c) ++
    copyLayer 0 (m + W) m

end ShorCleanCompile


