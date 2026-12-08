-- Prove2me | Definitions.hex_04.hex_46.Def_StreamDQI_Circuits
-- name    : StreamDQI_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:08.809075+00:00
-- url     : https://prove2.me/theorems/0446a5ab-d94a-50ec-9cd7-928e70c3a950
-- title:
--   Unitary circuits on amplitude vectors, binary registers, the qubit embedding of Ψ and the register layout of Lemma 5.5
-- statement:
--   - A circuit instruction is **unitary** if it is a one- or two-qubit gate; `runVec` applies a list of such gates to an amplitude vector on $\{0,1\}^m$; `ket x` is the basis vector $|x\rangle$.
--   - Field elements are held in binary on $\lceil\log_2q\rceil$ qubits (least significant bit first); `basisOf pos val` is the configuration holding the bits `val` at positions `pos` and $0$ elsewhere.
--   - `embedErr pos c₀ ψ`: the qubit vector whose amplitude on the configuration that holds the binary code of $e\in\Sigma^n$ on the register `pos` and agrees with $c_0$ elsewhere is $\psi(e)$, and $0$ on every other configuration.
--   - The layout of Lemma 5.5: an error register, one flag qubit and an augmented-syndrome register for $H_Re=(G_He,e_R)\in\mathbb F_q^K\times\Sigma^R$ (`augSyn`).
--
--   **Formalization Note** These are encodings for stating "prepare $|\Psi\rangle$" and "implement $\Pi_R$ and $|e\rangle\mapsto|H_Re\rangle$" in the gate model; they add no assumption.
-- source:
--   arXiv:2610.01902v2, Lemma 4.3, p. 19; Lemma 5.5, p. 24; gate model, pp. 19 and 24

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

namespace StreamDQI

/-! Unitary circuits acting on amplitude vectors, binary registers, and the embedding of the
state `|Ψ⟩` into qubits (arXiv:2610.01902v2, Lemma 4.3, p. 19, and Lemma 5.5, p. 24). The gate set
is that of `QInstr` (arbitrary one- and two-qubit unitaries, p. 19 and p. 24). -/

/-- A circuit instruction is unitary: a one- or two-qubit gate (no measurement, no reset). -/
def QInstr.IsUnitary {m : ℕ} : QInstr m → Prop
  | .u1 _ _ => True
  | .u2 _ _ _ _ => True
  | .meas _ => False
  | .reset _ => False

/-- The action of a unitary instruction on an amplitude vector (measurements and resets, which
are excluded by `IsUnitary` wherever this is used, act as the identity here). -/
noncomputable def QInstr.applyVec {m : ℕ} : QInstr m → (QReg m → ℂ) → (QReg m → ℂ)
  | .u1 k U, v => (liftU1 k (U : Matrix Bool Bool ℂ)).mulVec v
  | .u2 j k _ U, v => (liftU2 j k (U : Matrix (Bool × Bool) (Bool × Bool) ℂ)).mulVec v
  | .meas _, v => v
  | .reset _, v => v

/-- Run a unitary circuit (a list of one- and two-qubit gates) on an amplitude vector. -/
noncomputable def runVec {m : ℕ} (P : List (QInstr m)) (v : QReg m → ℂ) : QReg m → ℂ :=
  P.foldl (fun w ins => ins.applyVec w) v

/-- The computational basis vector `|x⟩`. -/
noncomputable def ket {m : ℕ} (x : QReg m) : QReg m → ℂ := by
  classical
  exact fun y => if y = x then 1 else 0

/-- The number of bits `⌈log₂ q⌉` of the binary register holding one field element
(`x ↦ x.val < q ≤ 2^{⌈log₂ q⌉}`). -/
def bw (q : ℕ) : ℕ := Nat.clog 2 q

/-- The basis configuration that holds the bits `val i` at the positions `pos i` and `0`
(`false`) on every other qubit. -/
noncomputable def basisOf {m : ℕ} {ι : Type} (pos : ι ↪ Fin m) (val : ι → Bool) : QReg m := by
  classical
  exact fun p => if h : ∃ i, pos i = p then val (Classical.choose h) else false

/-- The configuration `c₀` overwritten on the register `pos` by the binary code of `e ∈ Σ^n`:
bit `t` of coordinate `j` of block `i` is bit `t` of `(e_i)_j.val` (least significant first). -/
noncomputable def overwriteErr {q ℓ m : ℕ} (pos : Fin (q - 1) × Fin ℓ × Fin (bw q) ↪ Fin m)
    (c₀ : QReg m) (e : Fin (q - 1) → Sym q ℓ) : QReg m := by
  classical
  exact fun p => if h : ∃ x, pos x = p then
      (e (Classical.choose h).1 (Classical.choose h).2.1).val.testBit (Classical.choose h).2.2
    else c₀ p

/-- The embedding of a vector `ψ ∈ (ℂ^Σ)^{⊗n}` into the qubits: the amplitude of the
configuration that holds the binary code of `e` on the register `pos` and agrees with the fixed
configuration `c₀` elsewhere is `ψ(e)`; every other configuration has amplitude `0`. -/
noncomputable def embedErr {q ℓ m : ℕ} [Fact q.Prime]
    (pos : Fin (q - 1) × Fin ℓ × Fin (bw q) ↪ Fin m) (c₀ : QReg m)
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) : QReg m → ℂ := by
  classical
  exact fun x => ∑ e : Fin (q - 1) → Sym q ℓ, if x = overwriteErr pos c₀ e then ψ e else 0

/-- The register layout of Lemma 5.5 (p. 24): the error register (`n · ℓ` field elements), one
flag qubit, and the augmented-syndrome register for `H_R e = (G_H e, e_R) ∈ 𝔽_q^{K} × Σ^R`. -/
abbrev Lemma55Reg (q ℓ : ℕ) (R : Finset (Fin (q - 1))) : Type :=
  (Fin (q - 1) × Fin ℓ × Fin (bw q)) ⊕ Unit ⊕ ((Fin (Kdim q ℓ) ⊕ ({i // i ∈ R} × Fin ℓ)) × Fin (bw q))

/-- The register contents for an error `e`, a flag bit `f` and an augmented syndrome
`(s, v) ∈ 𝔽_q^K × Σ^R`, in binary (least significant bit first). -/
def lemma55Bits {q ℓ : ℕ} {R : Finset (Fin (q - 1))} (e : Fin (q - 1) → Sym q ℓ) (f : Bool)
    (s : Fin (Kdim q ℓ) → ZMod q) (v : {i // i ∈ R} → Sym q ℓ) : Lemma55Reg q ℓ R → Bool
  | .inl x => (e x.1 x.2.1).val.testBit x.2.2
  | .inr (.inl _) => f
  | .inr (.inr (.inl r, t)) => (s r).val.testBit t
  | .inr (.inr (.inr (i, j), t)) => (v i j).val.testBit t

/-- The augmented syndrome `H_R e = (G_H e, e_R)` (p. 21), with `a_i = i` and `K = ℓ n / 2`. -/
noncomputable def augSyn {q ℓ : ℕ} (R : Finset (Fin (q - 1))) (e : Fin (q - 1) → Sym q ℓ) :
    (Fin (Kdim q ℓ) → ZMod q) × ({i // i ∈ R} → Sym q ℓ) :=
  (GH (Kdim q ℓ) (evalPt q) e, fun i => e i.1)

end StreamDQI


