-- Prove2me | Definitions.hex_f1.hex_53.Def_GL2QFT_Circuits_TrialBatch
-- name    : GL2QFT_Circuits_TrialBatch
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T17:13:13.496148+00:00
-- url     : https://prove2.me/theorems/f153b848-8598-5246-a394-acf2cbe75f2c
-- title:
--   Clifford+T gate schedule for a batch of coherent trials and a reversible decoder
-- statement:
--   For an $m$-bit input, $W$-bit frequency registers, $M$ trials of width $t$ and a decoder of width $d$, reserve $m+W$ prefix wires, $M$ separate trial blocks, and one decoder block. Copy the native input into each trial with CNOT gates, execute the supplied trial circuit on each block, and copy both frequency registers from each block into the decoder in trial order. Execute the supplied decoder, then use three layers of CNOTs to swap the $W$ answer wires to the front. The logical tensor power of a local vector $v$ has amplitude $\prod_i v(q_i)$ at the ordered tuple $q$.
-- source:
--   Explicit register layout and gate schedule constructed for the mission’s coherent repetition lemma, https://prove2.me/theorems/101fa2b6-3c12-5b49-9c0d-a8f26d365ccd. The tensor product, computational basis, and CNOT gates follow Ronald de Wolf, Quantum Computing: Lecture Notes, §§2.1–2.2 (measurement and tensor products), https://arxiv.org/abs/1907.09415.

import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

namespace GL2QFT.Circuits.TrialBatch

/-- A batch has an input and answer prefix, a block for each trial, and a decoder block. -/
def start (m W i t : ℕ) := m + W + i*t

def wires (m W M t d : ℕ) := start m W M t + d

/-- Tag zero copies a bit by CNOT. Tags one and two run the supplied trial and
decoder circuits at the indicated offset. -/
abbrev Piece := ℕ × ℕ × ℕ

def copies (src dst : ℕ) (js : List ℕ) : List Piece := js.map fun j => (0,src+j,dst+j)

def plan (m W M t : ℕ) : List Piece :=
  let off := start m W M t
  let ans := off+2*M*W
  ((List.range M).flatMap fun i => copies 0 (start m W i t) (List.range m)) ++
  ((List.range M).map fun i => (1,start m W i t,0)) ++
  ((List.range M).flatMap fun i =>
    copies (start m W i t+m) (off+2*i*W) (List.range (2*W))) ++
  [(2,off,0)] ++ copies 0 ans (List.range W) ++ copies ans 0 (List.range W) ++
  copies 0 ans (List.range W)

def place {b : ℕ} (T off : ℕ) (c : List (Instr b)) : List (Instr T) :=
  if h : off+b ≤ T then mapCirc (shiftEmb off b T h) c else []

def emit {t d : ℕ} (T : ℕ) (c : List (Instr t)) (r : List (Instr d)) (p : Piece) :
    List (Instr T) :=
  if p.1=0 then
    if h : p.2.1<T ∧ p.2.2<T ∧ p.2.1≠p.2.2 then
      [.cnot ⟨p.2.1,h.1⟩ ⟨p.2.2,h.2.1⟩ (fun e => h.2.2 (congrArg Fin.val e))]
    else []
  else if p.1=1 then place T p.2.1 c else place T p.2.1 r

def circuit {t d : ℕ} (m W M : ℕ) (c : List (Instr t)) (r : List (Instr d)) :
    List (Instr (wires m W M t d)) :=
  (plan m W M t).flatMap (emit (wires m W M t d) c r)

/-- The tensor power in computational-basis coordinates, including the empty product. -/
def tensorArray {K : Type} [Fintype K] (M : ℕ) (v : EuclideanSpace ℂ K) :
    EuclideanSpace ℂ (Fin M → K) := WithLp.toLp 2 fun q => ∏ i, v (q i)

/-- The local physical basis string after a valid trial at a fixed input. -/
def block {m L : ℕ} (t W N : ℕ) (s : Qubits m) (label : ZMod N → Qubits L)
    (u v a : ZMod N) : Qubits t :=
  padTo t (Fin.append (Fin.append s (Fin.append (zmodCode W N u) (zmodCode W N v))) (label a))

/-- The basis action expected of the supplied clean reversible decoder. -/
def DecoderAction (N W M anc : ℕ) (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ)
    (c : List (Instr ((2*M+1)*W+anc))) : Prop :=
  ∀ q : Qubits ((2*M+1)*W+anc),
    let totW := (2*M+1)*W+anc
    let readReg := fun (off : ℕ) =>
      ∑ j : Fin W, if h : off+j.val<totW then (if q ⟨off+j.val,h⟩ then 2^j.val else 0) else 0
    (∀ p : Fin totW, (2*M+1)*W ≤ p.val → q p=false) →
    (∀ i : Fin M, readReg (2*i.val*W)<N ∧ readReg ((2*i.val+1)*W)<N) →
    act (circUnitary c) (ket q) = ket (fun p : Fin totW =>
      if 2*M*W ≤ p.val ∧ p.val < (2*M+1)*W then
        let uvs := List.ofFn fun i : Fin M => (readReg (2*i.val*W),readReg ((2*i.val+1)*W))
        xor (q p) (Nat.testBit (decode N W uvs) (p.val-2*M*W))
      else q p)
end GL2QFT.Circuits.TrialBatch


