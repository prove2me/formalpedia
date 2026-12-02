-- Prove2me | Definitions.hex_80.hex_cd.Def_GL2QFT_Circuits_ShorFourierSampling
-- name    : GL2QFT_Circuits_ShorFourierSampling
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T16:08:41.610029+00:00
-- url     : https://prove2.me/theorems/80cd0e51-3d9d-52cf-ba47-bda637563527
-- title:
--   Fourier measurement law and reversible readout for cyclic discrete logarithms
-- statement:
--   Fix a cyclic order $N\geq 1$ and a discrete logarithm $d\in\mathbb Z/N\mathbb Z$. The power-product oracle records the label $t=a+db$ for uniformly prepared exponents $a,b$. If $F_N$ is the normalized cyclic Fourier matrix, the probability of observing the frequency pair $(u,v)$ is
--
--   $$
--   P_d(u,v)=\sum_t\left|\frac1N\sum_b F_N(u,t-db)F_N(v,b)\right|^2.
--   $$
--
--   For $M$ independent runs, a decoder receives the ordered list of $M$ pairs of least nonnegative residues. Its ideal probability of missing a specified $W$-bit word is the sum of the product probabilities over transcripts that produce a different word. The reversible decoder interface specifies a uniformly printed polynomial-size circuit that XORs its answer into a designated register, preserves the sample registers and restores the auxiliary wires initialized to zero.
-- source:
--   Childs and van Dam, Quantum algorithms for algebraic problems, §IV.B.2, Algorithm 3, steps 3–7 and equations (37)–(41), https://arxiv.org/pdf/0812.0380#page=10. Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, §6.4.1, proof of Lemma 6.8, https://arxiv.org/abs/2608.28573. The reversible readout layout is that of GL2QFT.Circuits.shorDlog_gcdRecover_circuit, https://prove2.me/theorems/b5accb55-101a-4403-9b8a-614bf670a47e

import Definitions.hex_67.hex_2d.Def_GL2QFT_Circuits_ShorCleanRecovery

set_option autoImplicit false
noncomputable section

open Classical GL2QFT QAlgorithms QAlgorithms.Complexity

namespace GL2QFT.Circuits.ShorSampling

/-- Probability of the two Fourier frequencies, summed over the distinct power-product labels.
The free input index on the fibre above t is b, with a = t − d*b. -/
def frequencyMass {N : ℕ} [NeZero N] (d u v : ZMod N) : ℝ :=
  ∑ t : ZMod N, ‖FieldData.isqrt N ^ 2 *
    ∑ b : ZMod N, qftModMat N u (t - d * b) * qftModMat N v b‖ ^ 2

def word (W n : ℕ) : Qubits W := fun j => n.testBit j.val

def transcript {N M : ℕ} (u v : Fin M → ZMod N) : List (ℕ × ℕ) :=
  List.ofFn fun i => ((u i).val, (v i).val)

/-- The ideal wrong-answer probability after independent Fourier experiments and a
deterministic classical readout. The decoder sees ordinary integer representatives. -/
def idealBad {N : ℕ} [NeZero N] (M W : ℕ) (d : ZMod N)
    (decode : ℕ → ℕ → List (ℕ × ℕ) → ℕ) (answer : Qubits W) : ℝ :=
  ∑ u : Fin M → ZMod N, ∑ v : Fin M → ZMod N,
    if word W (decode N W (transcript u v)) = answer then 0
    else ∏ i, frequencyMass d (u i) (v i)

/-- A uniformly printed reversible XOR readout with clean auxiliary wires. The two
sample registers for trial i occupy blocks 2i and 2i+1, followed by the answer. -/
def HasDecoder (P : FieldData → Prop) (N W : FieldData → ℕ) (M : FieldData → ℕ → ℕ)
    (rec : ℕ → ℕ → List (ℕ × ℕ) → ℕ) : Prop :=
  ∃ (ancW : FieldData → ℕ → ℕ) (f : Str → Str) (c_anc c_len : ℕ),
    PolyTimeComputable f ∧
    (∀ D, P D → ∀ k, ancW D k ≤ c_anc * (Nat.log 2 D.q + k + 2) ^ c_anc) ∧
    (∀ D, P D → ∀ k, ∃ c : List (Instr ((2 * M D k + 1) * W D + ancW D k)),
        f (D.encData ++ encNat k) = encNat ((2 * M D k + 1) * W D + ancW D k) ++ encLayer c ∧
        c.length ≤ c_len * (Nat.log 2 D.q + k + 2) ^ c_len ∧
        ∀ (q : Qubits ((2 * M D k + 1) * W D + ancW D k)),
          let totW := (2 * M D k + 1) * W D + ancW D k
          let readReg := fun (off : ℕ) =>
            ∑ j : Fin (W D), if h : off + j.val < totW then (if q ⟨off + j.val, h⟩ then 2 ^ j.val else 0) else 0
          (∀ (p : Fin totW), (2 * M D k + 1) * W D ≤ p.val → q p = false) →
          (∀ i : Fin (M D k), readReg (2 * i.val * W D) < N D ∧ readReg ((2 * i.val + 1) * W D) < N D) →
          act (circUnitary c) (ket q) =
            ket (fun p : Fin totW =>
              if 2 * M D k * W D ≤ p.val ∧ p.val < (2 * M D k + 1) * W D then
                let uvs := List.ofFn fun i : Fin (M D k) =>
                  (readReg (2 * i.val * W D), readReg ((2 * i.val + 1) * W D))
                xor (q p) (Nat.testBit (rec (N D) (W D) uvs) (p.val - 2 * M D k * W D))
              else q p))

end GL2QFT.Circuits.ShorSampling


