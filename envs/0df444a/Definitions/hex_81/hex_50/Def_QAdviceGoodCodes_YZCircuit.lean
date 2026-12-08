-- Prove2me | Definitions.hex_81.hex_50.Def_QAdviceGoodCodes_YZCircuit
-- name    : QAdviceGoodCodes_YZCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:13.347204+00:00
-- url     : https://prove2.me/theorems/8150752d-4931-5291-a368-6bcb6829b3b6
-- title:
--   Circuits for $\mathsf{BiasedYZ}$ (Figure 1) and the advice state $|\mathsf{adv}_H\rangle$ (Definition 5.21)
-- statement:
--   - **Binary representation.** Field elements are written through coordinates in an $\mathbb F_r$-basis (an additive isomorphism $e:\mathbb F\cong\mathbb F_r^m$), each coordinate in $\lceil$size$(r)\rceil$ bits; symbols and words by concatenation.
--   - **Advice register** (Definition 5.21): a flag qubit, $2n$ symbol registers and $n$ symbol registers. $|\mathsf{adv}_H\rangle=(\bigotimes_i|\phi_{i,0}\rangle\otimes|\phi_{i,1}\rangle)\otimes|\psi\rangle$ (flag $0$), $|\phi_{i,b}\rangle$ uniform over $S_{i,b}=\{e:H(i,e)=b\}$ and $|\psi\rangle$ uniform over $C$, if every $S_{i,b}\neq\emptyset$; otherwise $|\bot\rangle$ (flag $1$, all else $0$).
--   - **Circuits.** Qubits indexed by a finite set; gates $H,S,T,X,\mathrm{CNOT}$ and the **decoder gate** $|a\rangle|u\rangle\mapsto|a\rangle|u-\mathrm{Dec}(a)\rangle$ on two blocks of $n$ symbol registers (step 4 of Figure 1; strings whose blocks do not encode words are fixed); input $b$ and the advice on designated qubits, $|0\rangle$ elsewhere; the output register A measured at the end; counts of elementary and decoder gates.
--   - **Exact Figure 1 distribution**: on honest advice, register A starts in $\bigotimes_i|\phi_{i,b_i}\rangle=\sum_eW^{H,b}(e)|e\rangle$ and B in $|\psi\rangle=\sum_uV(u)|u\rangle$; steps 2-5 with exact QFTs give $\Pr[v]=\sum_y|(\text{final state})(v,y)|^2$.
--   - A circuit **implements $\mathsf{BiasedYZ}_{\mathrm{Dec}}$ with precision $\varepsilon$** if for every $H$ with all $S_{i,b}\ne\emptyset$, every $b$ and every set $A$ of words, its probability of outputting a word in $A$ is within $\varepsilon$ of the exact Figure 1 probability.
--
--   **Formalization Note** The decoder gate is the unitary $U_F$ of Lemma 5.10 with $F=\mathrm{Dec}_{C^\perp}$ realized as one gate whose cost is the paper's $T_{\mathrm{Dec}}$. Precision is total variation of the output distribution; the paper's QFT error $2^{-4\lambda}/4$ in operator norm gives total variation $\le2^{-4\lambda}$ by Lemma 5.9.
-- source:
--   arXiv:2602.09385v2, Definition 5.21 and Figure 1, pp. 17-18; proof of Theorem 5.22, p. 18

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

/-!
Qubit-level circuits for the biased Yamakawa–Zhandry algorithm `BiasedYZ_{Dec}` of Figure 1 and the
advice state `|adv_H⟩` of Definition 5.21 (arXiv:2602.09385v2, pp. 17–18; proof of Theorem 5.22,
p. 18).

* Field elements of `F` (`|F| = q = r^m`, `r = char F`) are written in binary through
  coordinates in an `F_r`-basis: an additive isomorphism `e : F ≃+ (F_r)^m` (any additive map
  between `F_r`-vector spaces is `F_r`-linear), each coordinate in `Nat.size r` bits.
* A circuit acts on qubits indexed by a finite type `Q`, with gates `H, S, T, X, CNOT` (the
  fixed finite universal gate set of the platform's published circuit models) and one extra gate
  type, the decoder gate `|a⟩|u⟩ ↦ |a⟩|u − Dec(a)⟩` on two blocks of `n` symbol registers (step 4 of
  Figure 1, the unitary `U_F` of Lemma 5.10 with `F = Dec`), whose cost is the decoding time
  `T_Dec`.
* `Implements` says that, on every honest advice state `|adv_H⟩ ≠ |⊥⟩` and every `b`, the
  distribution of the measured output register is within total variation `ε` of the exact
  Figure 1 distribution (exact QFTs), in which the output `v` has probability
  `∑_y |yzOut V W^{H,b} Dec (v, y)|²`.
-/

namespace QAdviceGoodCodes

open scoped ComplexConjugate

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The bit positions of one symbol of `Σ = F^s`: symbol entry `j < s`, coordinate `l < m`, bit
`k < w`. -/
abbrev SymBit (s m w : ℕ) : Type := Fin s × Fin m × Fin w

/-- The binary representation of a symbol `σ ∈ F^s` through the coordinate map `e`: bit `k` of
the `l`-th coordinate `e(σ_j)_l ∈ F_r` (its least nonnegative representative). -/
noncomputable def symBits {s m : ℕ} (e : F ≃+ (Fin m → ZMod (ringChar F))) (σ : Fin s → F) :
    SymBit s m (Nat.size (ringChar F)) → Bool :=
  fun jlk => ((e (σ jlk.1)) jlk.2.1).val.testBit jlk.2.2

/-- The binary representation of a word `v ∈ Σ^n`: symbol `i`, then `symBits`. -/
noncomputable def wordBits {n s m : ℕ} (e : F ≃+ (Fin m → ZMod (ringChar F))) (v : Word (Fin n) s F) :
    Fin n × SymBit s m (Nat.size (ringChar F)) → Bool :=
  fun ib => symBits e (v ib.1) ib.2

/-- The qubits of the advice register (Definition 5.21, p. 17): a flag qubit (`|⊥⟩` has flag `1`),
the `2n` symbol registers holding `|φ_{i,0}⟩, |φ_{i,1}⟩` and the `n` symbol registers holding
`|ψ⟩`. -/
abbrev AdvBit (n s m w : ℕ) : Type :=
  Unit ⊕ (Fin n × Bool × SymBit s m w) ⊕ (Fin n × SymBit s m w)

open Classical in
/-- The amplitudes of the **advice state** `|adv_H⟩` (Definition 5.21, pp. 17–18) on the advice
qubits: if every `S_{i,b} = {e ∈ Σ : H(i, e) = b}` is nonempty, the flag is `0` and the state is
`(⊗_i |φ_{i,0}⟩ ⊗ |φ_{i,1}⟩) ⊗ |ψ⟩`, with `|φ_{i,b}⟩` uniform over `S_{i,b}` and `|ψ⟩` uniform over
`C`; otherwise it is `|⊥⟩` (flag `1`, all other qubits `0`). -/
noncomputable def advAmp {n s m : ℕ} (e : F ≃+ (Fin m → ZMod (ringChar F)))
    (C : Set (Word (Fin n) s F)) (H : Fin n → (Fin s → F) → Bool)
    (z : AdvBit n s m (Nat.size (ringChar F)) → Bool) : ℂ :=
    if ∀ i b, ∃ σ, H i σ = b then
      if z (Sum.inl ()) = false then
        (∏ i, ∏ b : Bool,
          (if ∃ σ, H i σ = b ∧ (fun k => z (Sum.inr (Sum.inl (i, b, k)))) = symBits e σ
            then ((Real.sqrt ((preimg (H i) b).card : ℝ) : ℝ) : ℂ)⁻¹ else 0)) *
        (if ∃ u ∈ C, (fun ik => z (Sum.inr (Sum.inr ik))) = wordBits e u
          then ((Real.sqrt (C.ncard : ℝ) : ℝ) : ℂ)⁻¹ else 0)
      else 0
    else if z = fun a => decide (a = Sum.inl ()) then 1 else 0

/-- A gate of a `BiasedYZ` circuit on qubits `Q`: one of `H, S, T, X, CNOT`, or the decoder gate
`dec a u` acting on the two blocks of `n` symbol registers at the qubits `a` (register A) and
`u` (register B). -/
inductive YZGate (Q : Type) (n s m w : ℕ) where
  | h (i : Q)
  | s (i : Q)
  | t (i : Q)
  | x (i : Q)
  | cnot (i j : Q)
  | dec (a u : Fin n × SymBit s m w → Q)

open Classical in
/-- The basis string `z` with the qubits `u k` overwritten by `β k`. -/
noncomputable def overwrite {Q K : Type} (z : Q → Bool) (u : K → Q) (β : K → Bool) : Q → Bool :=
  fun q => if h : ∃ k, u k = q then β h.choose else z q

namespace YZGate

variable {Q : Type} [DecidableEq Q] {n s m : ℕ}

/-- A gate is well formed: `CNOT` has distinct control and target; the decoder gate acts on two
disjoint blocks of distinct qubits. -/
def WellFormed : YZGate Q n s m (Nat.size (ringChar F)) → Prop
  | .cnot i j => i ≠ j
  | .dec a u => Function.Injective a ∧ Function.Injective u ∧ ∀ k k', a k ≠ u k'
  | _ => True

open Classical in
/-- The action of a gate on an amplitude vector `ψ : (Q → Bool) → ℂ`. The decoder gate is the
permutation `|a⟩|u⟩ ↦ |a⟩|u − Dec(a)⟩` of the basis strings whose blocks encode words (strings
whose blocks do not both encode words are fixed): its action is
`(Uψ)(z) = ψ(z with block u replaced by u + Dec(a))`. -/
noncomputable def apply (e : F ≃+ (Fin m → ZMod (ringChar F)))
    (Dec : Word (Fin n) s F → Word (Fin n) s F) :
    YZGate Q n s m (Nat.size (ringChar F)) → ((Q → Bool) → ℂ) → ((Q → Bool) → ℂ)
  | .h i => fun ψ z => ∑ b : Bool,
      ((if z i && b then -1 else 1) / ((Real.sqrt 2 : ℝ) : ℂ)) * ψ (Function.update z i b)
  | .s i => fun ψ z => (if z i then Complex.I else 1) * ψ z
  | .t i => fun ψ z => (if z i then Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) else 1) * ψ z
  | .x i => fun ψ z => ψ (Function.update z i (!z i))
  | .cnot i j => fun ψ z => ψ (Function.update z j (xor (z j) (z i)))
  | .dec a u => fun ψ z =>
        if h : ∃ A U : Word (Fin n) s F, (fun k => z (a k)) = wordBits e A ∧
            (fun k => z (u k)) = wordBits e U
        then ψ (overwrite z u (wordBits e (h.choose_spec.choose + Dec h.choose)))
        else ψ z

/-- The gate is a decoder gate. -/
def isDec : YZGate Q n s m (Nat.size (ringChar F)) → Bool
  | .dec _ _ => true
  | _ => false

end YZGate

/-- A circuit implementing `BiasedYZ` for codes in `Σ^n`, `Σ = F^s` with `m` coordinates of
`Nat.size r` bits per field element, on the qubits `Q`: the input `b ∈ {0,1}^n` on the qubits
`bIn`, the advice on the qubits `advIn`, every other qubit initialized to `|0⟩`, a list of gates
applied in order, and the output register A (`n` symbol registers) at the qubits `outA`, measured
in the standard basis at the end. -/
structure YZCircuit (F : Type) [Field F] [Fintype F] [DecidableEq F] (Q : Type) [Fintype Q]
    [DecidableEq Q] (n s m : ℕ) where
  bIn : Fin n → Q
  advIn : AdvBit n s m (Nat.size (ringChar F)) → Q
  outA : Fin n × SymBit s m (Nat.size (ringChar F)) → Q
  gates : List (YZGate Q n s m (Nat.size (ringChar F)))
  bIn_inj : Function.Injective bIn
  advIn_inj : Function.Injective advIn
  disjoint : ∀ i a, bIn i ≠ advIn a
  wellFormed : ∀ g ∈ gates, g.WellFormed

namespace YZCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n s m : ℕ}

/-- The number of elementary gates (`H, S, T, X, CNOT`). -/
def elemCount (Circ : YZCircuit F Q n s m) : ℕ := (Circ.gates.filter fun g => !g.isDec).length

/-- The number of decoder gates. -/
def decCount (Circ : YZCircuit F Q n s m) : ℕ := (Circ.gates.filter fun g => g.isDec).length

open Classical in
/-- The initial state: `b` on `bIn`, `|adv_H⟩` on `advIn`, `|0⟩` on every other qubit. -/
noncomputable def initState (Circ : YZCircuit F Q n s m) (e : F ≃+ (Fin m → ZMod (ringChar F)))
    (C : Set (Word (Fin n) s F)) (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool) :
    (Q → Bool) → ℂ := fun z =>
    if (∀ i, z (Circ.bIn i) = b i) ∧
        (∀ q, (∀ i, Circ.bIn i ≠ q) → (∀ a, Circ.advIn a ≠ q) → z q = false)
    then advAmp e C H (fun a => z (Circ.advIn a)) else 0

/-- The final state of the circuit on input `b` and advice `|adv_H⟩`. -/
noncomputable def finalState (Circ : YZCircuit F Q n s m) (e : F ≃+ (Fin m → ZMod (ringChar F)))
    (Dec : Word (Fin n) s F → Word (Fin n) s F) (C : Set (Word (Fin n) s F))
    (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool) : (Q → Bool) → ℂ :=
  Circ.gates.foldl (fun ψ g => g.apply e Dec ψ) (Circ.initState e C H b)

open Classical in
/-- `Pr[BiasedYZ(|adv_H⟩, b) outputs some v ∈ A]`: the probability that measuring the output
register gives the binary representation of a word in `A` (strings that encode no word are
failures). -/
noncomputable def outPr (Circ : YZCircuit F Q n s m) (e : F ≃+ (Fin m → ZMod (ringChar F)))
    (Dec : Word (Fin n) s F → Word (Fin n) s F) (C : Set (Word (Fin n) s F))
    (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool) (A : Set (Word (Fin n) s F)) : ℝ :=
  ∑ z : Q → Bool,
    if ∃ v ∈ A, (fun k => z (Circ.outA k)) = wordBits e v
    then Complex.normSq (Circ.finalState e Dec C H b z) else 0

end YZCircuit

/-- The exact output distribution of Figure 1 (exact QFTs) on input `b` with honest advice
`|adv_H⟩ ≠ |⊥⟩`: `Pr[v ∈ A] = ∑_{v ∈ A} ∑_y |yzOut V W^{H,b} Dec (v, y)|²`, where register A starts
in `⊗_i |φ_{i,b_i}⟩ = ∑_e W^{H,b}(e)|e⟩` and register B in `|ψ⟩ = ∑_u V(u)|u⟩`. -/
noncomputable def yzIdealPr {n s : ℕ} (C : Set (Word (Fin n) s F))
    (Dec : Word (Fin n) s F → Word (Fin n) s F) (H : Fin n → (Fin s → F) → Bool) (b : Fin n → Bool)
    (A : Set (Word (Fin n) s F)) : ℝ :=
  yzProb (codeInd C) (WHb H b) Dec (· ∈ A)

/-- The circuit **implements `BiasedYZ_{Dec}` with precision `ε`**: for every `H` with all
`S_{i,b}` nonempty (so `|adv_H⟩ ≠ |⊥⟩`), every input `b` and every set `A` of outputs, the
probability that the circuit outputs a word in `A` differs from that of the exact Figure 1
algorithm by at most `ε` (total variation distance `≤ ε`). -/
def Implements {Q : Type} [Fintype Q] [DecidableEq Q] {n s m : ℕ}
    (e : F ≃+ (Fin m → ZMod (ringChar F))) (Dec : Word (Fin n) s F → Word (Fin n) s F)
    (C : Set (Word (Fin n) s F)) (Circ : YZCircuit F Q n s m) (ε : ℝ) : Prop :=
  ∀ H : Fin n → (Fin s → F) → Bool, (∀ i b, ∃ σ, H i σ = b) → ∀ b : Fin n → Bool,
    ∀ A : Set (Word (Fin n) s F), |Circ.outPr e Dec C H b A - yzIdealPr C Dec H b A| ≤ ε

end QAdviceGoodCodes


