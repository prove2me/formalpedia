-- Prove2me | Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout
-- name    : GL2QFT_Circuits_CoherentFourierReadout
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T16:44:10.694163+00:00
-- url     : https://prove2.me/theorems/8854d7b6-23cb-5054-99f7-e8e01f04a70c
-- title:
--   Coherent Fourier-trial amplitudes and product states with retained labels
-- statement:
--   Let $N\geq1$ and let $F_N$ denote its normalized cyclic Fourier matrix. For a discrete logarithm $d$, the amplitude of frequencies $u,v$ and retained oracle label $t$ is
--   $$A_d(u,v,t)=\frac1N\sum_{b\bmod N} F_N(u,t-db)F_N(v,b).$$
--   For $M$ trials, the basis strings consist of three ordered tuples of residues and the amplitude is the product of the $M$ individual amplitudes. More generally, a controlled trial preserves its basis input $x$ and assigns an arbitrary amplitude $A_x(u,v,t)$ to its other three output registers. The input layout appends two zero frequency registers to $x$. The output layout stores $x$, both frequencies, and an injectively encoded label.
-- source:
--   Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, §6.4.1, proof of Lemma 6.8, https://arxiv.org/abs/2608.28573. Product amplitudes use the standard tensor-product convention of Ronald de Wolf, Quantum Computing: Lecture Notes, §§2.1–2.2 (measurement and tensor products), https://arxiv.org/abs/1907.09415.

import Definitions.hex_80.hex_cd.Def_GL2QFT_Circuits_ShorFourierSampling

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.ShorSampling

/-- Single-trial amplitudes with the power-product label retained. -/
def trialAmp {N : ℕ} [NeZero N] (d u v t : ZMod N) : ℂ :=
  FieldData.isqrt N ^ 2 * ∑ b : ZMod N, qftModMat N u (t - d*b) * qftModMat N v b

abbrev Outcomes (N M : ℕ) := (Fin M → ZMod N) × (Fin M → ZMod N) × (Fin M → ZMod N)

/-- Independent runs retain each frequency pair and each oracle output. -/
def productState {N M : ℕ} [NeZero N] (A : ZMod N → ZMod N → ZMod N → ℂ) :
    EuclideanSpace ℂ (Outcomes N M) :=
  WithLp.toLp 2 fun p => ∏ i, A (p.1 i) (p.2.1 i) (p.2.2 i)

/-- The input label is preserved. The next two registers contain the frequencies,
and the final register holds the retained label of one coherent trial. -/
def trialMat {X : Type} [DecidableEq X] {N : ℕ}
    (A : X → ZMod N → ZMod N → ZMod N → ℂ) :
    Matrix ((X × (ZMod N × ZMod N)) × ZMod N) X ℂ :=
  Matrix.of fun y x => if y.1.1 = x then A x y.1.2.1 y.1.2.2 y.2 else 0

def trialIn {X : Type} {m : ℕ} (cx : X → Qubits m) (W N : ℕ) :
    X → Qubits (m + (W + W)) :=
  fun x => appendCode cx (appendCode (zmodCode W N) (zmodCode W N)) (x,0,0)

def trialOut {X : Type} {m b : ℕ} (cx : X → Qubits m) (W N : ℕ)
    (label : ZMod N → Qubits b) :
    ((X × (ZMod N × ZMod N)) × ZMod N) → Qubits ((m + (W + W)) + b) :=
  appendCode (appendCode cx (appendCode (zmodCode W N) (zmodCode W N))) label

end GL2QFT.Circuits.ShorSampling


