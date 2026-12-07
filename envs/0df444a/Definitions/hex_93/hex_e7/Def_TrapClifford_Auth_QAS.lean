-- Prove2me | Definitions.hex_93.hex_e7.Def_TrapClifford_Auth_QAS
-- name    : TrapClifford_Auth_QAS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:25.429361+00:00
-- url     : https://prove2.me/theorems/93e720ce-bcdc-5a9b-af22-f6efb6f6d91b
-- title:
--   Trapdoored Clifford authentication: keys, $\mathrm{Enc}$, $\mathrm{Dec}$, real and ideal maps, completeness, $\varepsilon$-soundness (Definitions 4.1, 4.2)
-- statement:
--   Let $n=\ell+e$. A key $k=(C,P,\pi)$ consists of a trapdoored Clifford $C$ from a sampler (its signed tableau $\tau$, realized by a unitary with that tableau), a uniform Pauli $P$ (uniform label in $\mathbb F_2^{2n}$) and a uniform qubit permutation $\pi$. The key unitary is $C_k=P\pi C$, and the key has probability $p_S(\tau)/(4^n\,n!)$.
--
--   - $\mathrm{Enc}_k$ maps $|\psi\rangle\mapsto C_k(|\psi\rangle\otimes|0\rangle^{\otimes e})$.
--   - $\mathrm{Dec}_k$ applies $C_k^\dagger$ and measures the last $e$ qubits. It returns the first $\ell$ qubits on outcome $0^e$ and $|\perp\rangle$ otherwise; its output space is the message space plus one state $|\perp\rangle$.
--
--   All maps are given by explicit Kraus families.
--
--   **Definition 4.1.** *Completeness*: $\mathrm{Dec}_k\circ\mathrm{Enc}_k=\mathrm{id}_M$. *$\eta$-soundness against an attack* $\Lambda$ (a channel on the ciphertext and a side-information system $E$): there are completely positive maps $\Phi_{\mathrm{acc}},\Phi_{\mathrm{rej}}$ on $E$, given by Kraus families with $\sum K_{\mathrm{acc}}^\dagger K_{\mathrm{acc}}+\sum K_{\mathrm{rej}}^\dagger K_{\mathrm{rej}}=I$, such that
--   $$\tfrac12\bigl\|\mathbb E_k[(\mathrm{Dec}_k\otimes\mathrm{id}_E)\circ\Lambda\circ(\mathrm{Enc}_k\otimes\mathrm{id}_E)]-\mathcal I\bigr\|_\diamond\le\eta,\qquad\mathcal I(\rho_{ME})=(\mathrm{id}_M\otimes\Phi_{\mathrm{acc}})(\rho_{ME})+|\perp\rangle\langle\perp|\otimes\Phi_{\mathrm{rej}}(\mathrm{Tr}_M\rho_{ME}).$$
--
--   **Formalization Note** Attack channels are the published `WildeQIT.QChannel` (Kraus form) on $(\mathbb C^2)^{\otimes n}\otimes\mathbb C^{d_E}$ for any $d_E$. The diamond norm is the universal bound over reference systems and density operators, with the published trace norm.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Definitions 4.1, 4.2 (pp. 21–22)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored

set_option autoImplicit false

open scoped Kronecker
open Matrix

namespace TrapClifford

/-!
# Trapdoored Clifford authentication (Definitions 4.1, 4.2)

Hhan–Lee, arXiv:2610.01848v1, pp. 21–22. Messages are `ℓ` qubits, ciphertexts `n = ℓ + e`
qubits, `ε = 2^{−e}`. A key is `k = (C, P, π)`: a Clifford `C` from a trapdoored Clifford
sampler (its signed tableau `τ`, realized by the unitary `tabUnitary τ`), a uniform Pauli `P`
and a uniform qubit permutation `π`; `C_k = PπC`. `Enc_k(|ψ⟩) = C_k(|ψ⟩ ⊗ |0⟩^{⊗e})`; `Dec_k`
applies `C_k†`, measures the last `e` qubits and returns the first `ℓ` qubits on outcome `0^e`,
`⊥` otherwise. The output space of `Dec` is `Option (message basis)`, `none` standing for `|⊥⟩`.
All maps are written by explicit Kraus families.
-/

/-- The qubit permutation unitary `|x⟩ ↦ |x ∘ π⁻¹⟩` (qubit `i` is moved to position `π i`). -/
def permUnitary {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => if y = x ∘ π.symm then 1 else 0

/-- The key unitary `C_k = P π C` for `k = (τ, v, π)`. -/
noncomputable def keyUnitary {n : ℕ} (τ : SignedTableau n) (v : PauliLabel n)
    (π : Equiv.Perm (Fin n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliOp v * permUnitary π * tabUnitary τ

/-- The encoding isometry `|m⟩ ↦ C_k |m, 0^e⟩`. -/
noncomputable def encIso {ℓ e : ℕ} (V : Matrix (Fin (ℓ + e) → Bool) (Fin (ℓ + e) → Bool) ℂ) :
    Matrix (Fin (ℓ + e) → Bool) (Fin ℓ → Bool) ℂ :=
  fun y m => V y (Fin.append m fun _ => false)

/-- The tag (last `e` qubits) of a ciphertext basis string. -/
def tagOf {ℓ e : ℕ} (u : Fin (ℓ + e) → Bool) : Fin e → Bool := fun i => u (Fin.natAdd ℓ i)

/-- Rejected measurement outcomes: basis strings whose tag is not `0^e`. -/
abbrev RejIdx (ℓ e : ℕ) : Type := {u : Fin (ℓ + e) → Bool // tagOf u ≠ fun _ => false}

/-- Kraus operators of `Dec_k`: `none` is acceptance (`|m⟩⟨m, 0^e| C_k†`), `some u` is the
rejecting outcome `u` (`|⊥⟩⟨u| C_k†`). -/
noncomputable def decKraus {ℓ e : ℕ} (V : Matrix (Fin (ℓ + e) → Bool) (Fin (ℓ + e) → Bool) ℂ) :
    Option (RejIdx ℓ e) → Matrix (Option (Fin ℓ → Bool)) (Fin (ℓ + e) → Bool) ℂ
  | none => fun o y => match o with
    | some m => Vᴴ (Fin.append m fun _ => false) y
    | none => 0
  | some u => fun o y => match o with
    | some _ => 0
    | none => Vᴴ u.1 y

/-- The embedding `|m⟩ ↦ |m⟩` of messages into the output space of `Dec`. -/
def embedMsg {ℓ : ℕ} : Matrix (Option (Fin ℓ → Bool)) (Fin ℓ → Bool) ℂ :=
  fun o m => if o = some m then 1 else 0

/-- `|⊥⟩⟨m|`. -/
def botBra {ℓ : ℕ} (m : Fin ℓ → Bool) : Matrix (Option (Fin ℓ → Bool)) (Fin ℓ → Bool) ℂ :=
  fun o m' => if o = none ∧ m' = m then 1 else 0

/-- The probability that the sampler `S` (on input `[n]`) outputs a trapdoor whose operator has
signed tableau `τ`. -/
noncomputable def tabProb (S : Machine) (n : ℕ) (τ : SignedTableau n) : ℝ :=
  (prob S.prog (wordSize S.κ n) [n] (fun o => tabOf n o = τ)).toReal

/-- **Completeness** (Definition 4.1): `Dec_k ∘ Enc_k = id_M` for the key `C_k = V`. -/
def AuthComplete {ℓ e : ℕ} (V : Matrix (Fin (ℓ + e) → Bool) (Fin (ℓ + e) → Bool) ℂ) : Prop :=
  ∀ ρ : Matrix (Fin ℓ → Bool) (Fin ℓ → Bool) ℂ,
    ∑ d, decKraus V d * (encIso V * ρ * (encIso V)ᴴ) * (decKraus V d)ᴴ =
      embedMsg (ℓ := ℓ) * ρ * (embedMsg (ℓ := ℓ))ᴴ

/-- Kraus family of the real map `E_k[(Dec_k ⊗ id_E) ∘ Λ ∘ (Enc_k ⊗ id_E)]` for the trapdoored
Clifford authentication with sampler `S`, attack `Λ` on the ciphertext and side information `E`
of dimension `dE`; the key `(τ, v, π)` has probability `tabProb S τ / (4^n n!)`. -/
noncomputable def realAuthKraus (S : Machine) (ℓ e dE : ℕ)
    (Λ : WildeQIT.QChannel ((Fin (ℓ + e) → Bool) × Fin dE) ((Fin (ℓ + e) → Bool) × Fin dE)) :
    (SignedTableau (ℓ + e) × PauliLabel (ℓ + e) × Equiv.Perm (Fin (ℓ + e)) × Λ.ι ×
        Option (RejIdx ℓ e)) →
      Matrix (Option (Fin ℓ → Bool) × Fin dE) ((Fin ℓ → Bool) × Fin dE) ℂ :=
  fun k =>
    ((Real.sqrt (tabProb S (ℓ + e) k.1 / (4 ^ (ℓ + e) * (Nat.factorial (ℓ + e) : ℝ))) : ℂ)) •
      ((decKraus (keyUnitary k.1 k.2.1 k.2.2.1) k.2.2.2.2 ⊗ₖ (1 : Matrix (Fin dE) (Fin dE) ℂ)) *
        Λ.K k.2.2.2.1 *
        (encIso (keyUnitary k.1 k.2.1 k.2.2.1) ⊗ₖ (1 : Matrix (Fin dE) (Fin dE) ℂ)))

/-- Kraus family of the ideal map `I(ρ_ME) = (id_M ⊗ Φ_acc)(ρ_ME) + |⊥⟩⟨⊥| ⊗ Φ_rej(Tr_M ρ_ME)`
for maps `Φ_acc`, `Φ_rej` on `E` with Kraus operators `Ka`, `Kr`. -/
def idealAuthKraus {ℓ dE a b : ℕ} (Ka : Fin a → Matrix (Fin dE) (Fin dE) ℂ)
    (Kr : Fin b → Matrix (Fin dE) (Fin dE) ℂ) :
    (Fin a ⊕ (Fin b × (Fin ℓ → Bool))) →
      Matrix (Option (Fin ℓ → Bool) × Fin dE) ((Fin ℓ → Bool) × Fin dE) ℂ
  | Sum.inl i => embedMsg ⊗ₖ Ka i
  | Sum.inr jm => botBra jm.2 ⊗ₖ Kr jm.1

/-- **`η`-soundness for one attack** (Definition 4.1): there are completely positive maps
`Φ_acc`, `Φ_rej` on `E` (Kraus families) whose sum is trace preserving, such that the real map is
within half diamond distance `η` of the ideal map. -/
def AuthSoundAgainst (S : Machine) (ℓ e dE : ℕ)
    (Λ : WildeQIT.QChannel ((Fin (ℓ + e) → Bool) × Fin dE) ((Fin (ℓ + e) → Bool) × Fin dE))
    (η : ℝ) : Prop :=
  ∃ (a b : ℕ) (Ka : Fin a → Matrix (Fin dE) (Fin dE) ℂ) (Kr : Fin b → Matrix (Fin dE) (Fin dE) ℂ),
    ∑ i, (Ka i)ᴴ * Ka i + ∑ j, (Kr j)ᴴ * Kr j = 1 ∧
    HalfDiamondLE (realAuthKraus S ℓ e dE Λ) (idealAuthKraus (ℓ := ℓ) Ka Kr) η

end TrapClifford


