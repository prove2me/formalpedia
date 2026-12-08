-- Prove2me | Definitions.hex_59.hex_a2.Def_BHPRindler_Capacities
-- name    : BHPRindler_Capacities
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:46:57.326255+00:00
-- url     : https://prove2.me/theorems/59a2cec5-606f-5f77-8b77-79708aa5a2f7
-- title:
--   Entanglement transmission codes and $Q(N)$ (Definition 1), private codes and $Q_p(N,E)$ (Definitions 3–4), simultaneous codes (Theorem 7), entanglement-assisted codes and $Q_E$
-- statement:
--   A channel enters a coding problem through its tensor powers $N^{\otimes n}$ (a `ChannelFamily κ ι`: input $(\mathbb C^\kappa)^{\otimes n}$, output $\ell^2(\iota)^{\otimes n}$, $\iota$ finite or countable). Examples: `qfam N` (Kraus tensor powers of a finite channel), `idFam` (the noiseless channel), `isoFam V`/`compFam V` (the channel of an isometry and its complement, via $V^{\otimes n}$). Trace norms are unhalved.
--
--   * **Definition 1.** An $(n,k,\delta)$ entanglement transmission code is a pair of channels $A$ ($k$ qubits $\to$ input of $N^{\otimes n}$) and $B$ (output of $N^{\otimes n}\to k$ qubits) with $\|(\mathrm{id}\otimes B\circ N^{\otimes n}\circ A)(\Phi_{2^k})-\Phi_{2^k}\|_1\le\delta$. $Q$ is achievable if for every $\delta>0$ and all large $n$ an $(n,\lfloor nQ\rfloor,\delta)$ code exists; $Q(N)$ is the supremum of achievable rates (in $\overline{\mathbb R}$).
--   * **Definitions 3–4.** For a wiretap channel $(N,E)$ (same input), an $(n,k,\delta,\epsilon)$ private code also satisfies privacy: $\|(\mathrm{id}\otimes E^{\otimes n}\circ A)(\Phi_{2^k})-\pi_{2^k}\otimes(E^{\otimes n}\circ A)(\pi_{2^k})\|_1\le\epsilon$. $Q$ is achievable if for all $\delta,\epsilon>0$ and large $n$ such codes with $\lfloor nQ\rfloor$ qubits exist; $Q_p(N,E)$ is the supremum.
--   * **Simultaneous achievability** (Theorem 7): for every $\delta>0$ and large $n$ one encoder $A$ works for all $N_j$, each with its own decoder.
--   * **Entanglement-assisted codes** ([6], p. 8): Alice and Bob share $\Phi_e$ of any finite dimension $e$; $A$ encodes $k$ qubits together with Alice’s half, $B$ decodes from the output together with Bob’s half; error $\|(\mathrm{id}_R\otimes B\circ(N^{\otimes n}\circ A\otimes\mathrm{id}))(\Phi_{2^k}\otimes\Phi_e)-\Phi_{2^k}\|_1\le\delta$. $Q_E(N)$ is the supremum of achievable rates.
--
--   **Formalization Note** All capacities are operational, never the regularized coherent information. A rate $Q\le0$ gives $\lfloor nQ\rfloor_+=0$ and is achieved by the trivial code, so each set of rates is nonempty; suprema are taken in `EReal`, so no junk value arises. $Q_E$ is defined operationally (not by $\tfrac12\max I(A';B)$), so the milestone $Q_p(\mathrm{id},E)=Q_E(E_c)$ has content.
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Definition 1, pp. 5–6; Definitions 3–4, pp. 6–7; Theorem 7, p. 10; Q_E of [6], p. 8

import Mathlib
import Definitions.hex_12.hex_c9.Def_BHPRindler_Channels

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

noncomputable section

namespace BHPRindler

/-!
# Operational capacities: quantum, private quantum, simultaneous and entanglement-assisted

Brádler, Hayden, Panangaden, *Quantum Communication in Rindler Spacetime*, arXiv:1007.0997v3,
Definition 1 (pp. 5–6), Definitions 3–4 (pp. 6–7), Theorem 7 (p. 10) and the entanglement-assisted
quantum capacity `Q_E` of [6] quoted on p. 8.

A channel enters a coding problem through its tensor powers: a `ChannelFamily κ ι` assigns to
every block length `n` the map `N^{⊗n}` from operators on `(ℂ^κ)^{⊗n}` (index `Fin n → κ`, `κ`
finite) to operators on `ℓ²(ι)^{⊗n}` (index `Fin n → ι`, `ι` finite or countably infinite).
Encoders and decoders are `KrausChannel`s; `Φ_{2^k}` lives on `R ⊗ R'` with `R = R' = Fin (2^k)`;
trace norms are unhalved and `[0, ∞]`-valued (`DepolGaussian.traceNorm`).
Capacities are suprema in `EReal` of the achievable rates (the set always contains every rate
`≤ 0`, for which `⌊nQ⌋₊ = 0` and the trivial code is perfect).
-/

/-- The tensor powers `n ↦ N^{⊗n}` of a channel with finite input `κ` and output `ι`. -/
abbrev ChannelFamily (κ ι : Type) :=
  (n : ℕ) → Matrix (Fin n → κ) (Fin n → κ) ℂ → Matrix (Fin n → ι) (Fin n → ι) ℂ

/-- The tensor powers `N^{⊗n}` of a finite-dimensional channel `N` (Kraus form). -/
def qfam {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] (N : WildeQIT.QChannel a b) :
    ChannelFamily a b :=
  fun n => (ZeroCapacityChannels.tensorPow N n).apply

/-- The noiseless channel `id_A` and its tensor powers. -/
def idFam (κ : Type) : ChannelFamily κ κ := fun _ X => X

/-- The tensor powers `n ↦ Tr_{γ^n}(V^{⊗n} · V^{⊗n}†)` of the channel of `V : ℂ^κ → ℓ²(α × γ)`. -/
def isoFam {κ α γ : Type} [Fintype κ] (V : Matrix (α × γ) κ ℂ) : ChannelFamily κ α :=
  fun n => chanOfIso (isoPow V n)

/-- The tensor powers `n ↦ Tr_{α^n}(V^{⊗n} · V^{⊗n}†)` of the complementary channel of `V`. -/
def compFam {κ α γ : Type} [Fintype κ] (V : Matrix (α × γ) κ ℂ) : ChannelFamily κ γ :=
  fun n => compOfIso (isoPow V n)

/-- **Definition 1.** An `(n, k, δ)` entanglement transmission code for `N`: an encoding channel
`A` from the `k`-qubit system `R'` into the input of `N^{⊗n}` and a decoding channel `B` from the
output of `N^{⊗n}` to `k` qubits `C ≅ R'` with `‖(id ⊗ B ∘ N^{⊗n} ∘ A)(Φ_{2^k}) − Φ_{2^k}‖₁ ≤ δ` (2). -/
def IsEntTransCode {κ ι : Type} (N : ChannelFamily κ ι) (n k : ℕ) (δ : ℝ)
    (A : KrausChannel (Fin (2 ^ k)) (Fin n → κ)) (B : KrausChannel (Fin n → ι) (Fin (2 ^ k))) :
    Prop :=
  DepolGaussian.traceNorm
      (idTensor B.apply (idTensor (N n) (idTensor A.apply (maxEnt (Fin (2 ^ k))))) -
        maxEnt (Fin (2 ^ k))) ≤ ENNReal.ofReal δ

/-- **Definition 1.** `Q` is an achievable rate for entanglement transmission if for all `δ > 0`
and all sufficiently large `n` there exist `(n, ⌊nQ⌋, δ)` entanglement transmission codes. -/
def IsAchievableRate {κ ι : Type} (N : ChannelFamily κ ι) (Q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (A : KrausChannel (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊)) (Fin n → κ))
      (B : KrausChannel (Fin n → ι) (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊))),
      IsEntTransCode N n ⌊(n : ℝ) * Q⌋₊ δ A B

/-- **Definition 1.** The quantum capacity `Q(N)`: the supremum of all achievable rates. -/
def quantumCapacity {κ ι : Type} (N : ChannelFamily κ ι) : EReal :=
  sSup {x : EReal | ∃ Q : ℝ, IsAchievableRate N Q ∧ x = (Q : EReal)}

/-- **Definition 4.** An `(n, k, δ, ε)` private entanglement transmission code for the quantum
wiretap channel `(N, E)` (Definition 3: `N` from Alice to Bob, `E` from Alice to Eve, same
input): an encoding `A` from `k` qubits `R'` into the input of `N^{⊗n}` and a decoding `B` from the
output of `N^{⊗n}` to `k` qubits with
1. transmission: `‖(id ⊗ B ∘ N^{⊗n} ∘ A)(Φ_{2^k}) − Φ_{2^k}‖₁ ≤ δ`;
2. privacy: `‖(id ⊗ E^{⊗n} ∘ A)(Φ_{2^k}) − π_{2^k} ⊗ (E^{⊗n} ∘ A)(π_{2^k})‖₁ ≤ ε`. -/
def IsPrivateCode {κ ιB ιE : Type} (N : ChannelFamily κ ιB) (E : ChannelFamily κ ιE)
    (n k : ℕ) (δ ε : ℝ) (A : KrausChannel (Fin (2 ^ k)) (Fin n → κ))
    (B : KrausChannel (Fin n → ιB) (Fin (2 ^ k))) : Prop :=
  IsEntTransCode N n k δ A B ∧
    DepolGaussian.traceNorm
        (idTensor (E n) (idTensor A.apply (maxEnt (Fin (2 ^ k)))) -
          (maxMixed (Fin (2 ^ k)) ⊗ₖ E n (A.apply (maxMixed (Fin (2 ^ k)))))) ≤
      ENNReal.ofReal ε

/-- **Definition 4.** `Q` is an achievable rate for private entanglement transmission if for all
`δ, ε > 0` and all sufficiently large `n` there exist `(n, ⌊nQ⌋, δ, ε)` private codes. -/
def IsAchievablePrivateRate {κ ιB ιE : Type} (N : ChannelFamily κ ιB) (E : ChannelFamily κ ιE)
    (Q : ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (A : KrausChannel (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊)) (Fin n → κ))
      (B : KrausChannel (Fin n → ιB) (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊))),
      IsPrivateCode N E n ⌊(n : ℝ) * Q⌋₊ δ ε A B

/-- **Definition 4.** The private quantum capacity `Q_p(N, E)`: the supremum of all achievable
rates for private entanglement transmission. -/
def privateQuantumCapacity {κ ιB ιE : Type} (N : ChannelFamily κ ιB) (E : ChannelFamily κ ιE) :
    EReal :=
  sSup {x : EReal | ∃ Q : ℝ, IsAchievablePrivateRate N E Q ∧ x = (Q : EReal)}

/-- **Theorem 7 (notion).** `Q` is achievable for entanglement transmission *simultaneously* over
the channels `N_1, …, N_m` (common input, outputs `ι j`) with a single encoding: for all `δ > 0`
and all sufficiently large `n` there is one encoding `A` of `⌊nQ⌋` qubits into the input of the
`n` uses such that for every `j` some decoding `B_j` makes `(A, B_j)` an `(n, ⌊nQ⌋, δ)`
entanglement transmission code for `N_j`. -/
def IsSimultaneouslyAchievable {κ : Type} {m : ℕ} {ι : Fin m → Type}
    (N : (j : Fin m) → ChannelFamily κ (ι j)) (Q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ A : KrausChannel (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊)) (Fin n → κ),
      ∀ j : Fin m, ∃ B : KrausChannel (Fin n → ι j) (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊)),
        IsEntTransCode (N j) n ⌊(n : ℝ) * Q⌋₊ δ A B

/-- The joint initial state `Φ_{2^k} ⊗ Φ_e` of an entanglement-assisted code, as an operator on
`(R ⊗ T_B) ⊗ (R' ⊗ T_A)`: the reference `R` and Bob's share `T_B` of the assistance on the left,
Alice's message system `R'` and her share `T_A` on the right. -/
def eaInput (k e : ℕ) :
    Matrix ((Fin (2 ^ k) × Fin e) × (Fin (2 ^ k) × Fin e))
      ((Fin (2 ^ k) × Fin e) × (Fin (2 ^ k) × Fin e)) ℂ :=
  maxEnt (Fin (2 ^ k)) ⊗ₖ maxEnt (Fin e) |>.submatrix
    (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))

/-- An `(n, k, δ)` **entanglement-assisted** entanglement transmission code for `N` ([6], p. 8):
Alice and Bob share a maximally entangled state `Φ_e` of some finite dimension `e` on `T_A ⊗ T_B`;
the encoding `A` maps Alice's `k` message qubits `R'` together with `T_A` into the input of
`N^{⊗n}`, and the decoding `B` maps Bob's share `T_B` together with the output of `N^{⊗n}` to `k`
qubits, with `‖(id_R ⊗ B ∘ (N^{⊗n} ∘ A ⊗ id_{T_B}))(Φ_{2^k} ⊗ Φ_e) − Φ_{2^k}‖₁ ≤ δ`. -/
def IsEACode {κ ι : Type} (N : ChannelFamily κ ι) (n k e : ℕ) (δ : ℝ)
    (A : KrausChannel (Fin (2 ^ k) × Fin e) (Fin n → κ))
    (B : KrausChannel (Fin e × (Fin n → ι)) (Fin (2 ^ k))) : Prop :=
  DepolGaussian.traceNorm
      (idTensor B.apply
          ((idTensor (N n) (idTensor A.apply (eaInput k e))).submatrix
            (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) -
        maxEnt (Fin (2 ^ k))) ≤ ENNReal.ofReal δ

/-- `Q` is an achievable rate for entanglement-assisted entanglement transmission: for all
`δ > 0` and all sufficiently large `n` there is an `(n, ⌊nQ⌋, δ)` entanglement-assisted code
(with assistance of any finite dimension). -/
def IsAchievableEARate {κ ι : Type} (N : ChannelFamily κ ι) (Q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : ℕ,
    ∃ (A : KrausChannel (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊) × Fin e) (Fin n → κ))
      (B : KrausChannel (Fin e × (Fin n → ι)) (Fin (2 ^ ⌊(n : ℝ) * Q⌋₊))),
      IsEACode N n ⌊(n : ℝ) * Q⌋₊ e δ A B

/-- The (operational) **entanglement-assisted quantum capacity** `Q_E(N)` ([6], p. 8): the
supremum of the achievable entanglement-assisted rates. -/
def eaQuantumCapacity {κ ι : Type} (N : ChannelFamily κ ι) : EReal :=
  sSup {x : EReal | ∃ Q : ℝ, IsAchievableEARate N Q ∧ x = (Q : EReal)}

end BHPRindler


