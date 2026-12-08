-- Prove2me | Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC
-- name    : PDPCPolar_LOCC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:32.346485+00:00
-- url     : https://prove2.me/theorems/97c2db7b-5a08-501f-9992-7e8fe25e1b99
-- title:
--   The one-way LOCC protocol of Lemma 4: measurement of $\check A,\hat A$, teleportation of $\underline A$, and the net rate $(k-\ell)\log_2 d/m$
-- statement:
--   The protocol of the proof of Lemma 4, for an EACSS code and the data of Theorem 1. **Alice** holds $A^m$ and halves $T$ of $\ell$ maximally entangled qudit pairs $|\Phi\rangle_{TT'}^{\otimes\ell}$ (Bob holds $T'$). She applies $V$, measures $\check A$ in the standard basis (outcome $w$) and $\hat A$ in the Fourier basis $\{F|c\rangle\}$ (outcome $c$), and teleports each qudit of $\underline A$ by a generalized Bell measurement with effects $|\beta_{s,t}\rangle=d^{-1/2}\sum_x\omega^{tx}|x\rangle|x-s\rangle$ (outcome $(s,t)$). She sends the message $(w,c,s,t)$, i.e. $s_z+s_x+2\ell$ dits, and applies $F^\dagger$ to each qudit of $\bar A$. **Bob** applies the correction $Z^{t_j}X^{s_j}$ to $T'_j$, so that $T'$ holds $\underline A$; then $U_\Lambda$ controlled on $(w,T')$; $F^\dagger$ on $T'$, $U_\Gamma$ controlled on $(c,T')$, $F$ on $T'$; and the controlled-$\bar Z$ ($V$ on $A'^m$, controlled phase from $\bar R$ to $\bar A'$).
--
--   `loccBranch` is the unnormalized branch state for a message, `loccBarR` the output on $\bar A\bar R$ (the mixture over messages, traced over $B^m,E^m,T',A'^m$), and `netRate` $=(k-\ell)\log_2d/m$.
--
--   **Formalization Note.** The paper fixes no LOCC formalism; the protocol is pinned down by the proof's description and Figure 1. The $\ell$ consumed pairs are the protocol's resource state (one pair per qudit of $\underline A$); the dits sent are the size of the message type.
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Lemma 4 and its proof, p. 9; Figure 1, p. 3

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS

open Matrix
open scoped ComplexOrder

noncomputable section

namespace PDPCPolar

/-!
# The one-way LOCC implementation of `W U_Γ U_Λ V` (Lemma 4)

arXiv:2610.03674v1, Lemma 4 and its proof (p. 9), Figure 1 (p. 3).

The proof of Lemma 4: "Since the `Ǎ` and `Â` registers will anyway be discarded immediately after
the single control operations, we may replace those control operations by measurement and
classical communication. On the other hand, register `A̲` needs to be transmitted to Bob via
teleportation, at a cost of `ℓ` entangled pairs."

`loccBranch` is the (unnormalized) state of the protocol for the classical message
`μ = (w, c, s, t)`:

* **Alice**, holding `A^m` and the halves `T` of `ℓ` maximally entangled qudit pairs
  `|Φ⟩_{TT′}^{⊗ℓ}` (`maxEnt d UnderIdx`, Bob holds `T′`), applies `V`; measures `Ǎ` in the standard
  basis (outcome `w ∈ F_d^{s_z}`) and `Â` in the Fourier basis `{F|c⟩}` (outcome `c ∈ F_d^{s_x}`);
  and teleports each qudit `j` of `A̲`: a generalized Bell measurement on `A̲_j T_j` with effect
  vectors `|β_{s,t}⟩ = d^{−1/2} ∑_x ω^{tx} |x⟩|x − s⟩` (outcome `(s_j, t_j) ∈ F_d^2`). She sends
  `μ`, i.e. `s_z + s_x + 2ℓ` dits (`Msg`). She applies `F†` to each qudit of `Ā` (a local
  operation that commutes with everything else).
* **Bob** applies the teleportation correction `Z^{t_j} X^{s_j}` to `T′_j` (`X|i⟩ = |i+1⟩`), so that
  `T′` holds `A̲`; then `U_Λ` controlled on `(w, T′)`; then `F†` on `T′`, `U_Γ` controlled on
  `(c, T′)`, `F` on `T′`; then the controlled-`Z̄` (`V` on `A′^m` and the controlled phase from `R̄`
  to `Ā′`), exactly as in the coherent circuit `Psi`.

The output state of the protocol on `Ā R̄` is the mixture over all messages of the branch states,
traced over `B^m, E^m, T′, A′^m` (`loccBarR`).
-/

variable {d : ℕ} [NeZero d] {m : ℕ}
variable {β ε : Type} [Fintype β] [DecidableEq β] [Fintype ε] [DecidableEq ε]

namespace EACSSCode

variable (C : EACSSCode d m)

/-- The classical message of the protocol: `(w, c, s, t)` with `w ∈ F_d^{Ǎ}`, `c ∈ F_d^{Â}` and the
teleportation outcomes `s, t ∈ F_d^{A̲}` (`s_z + s_x + 2ℓ` dits). -/
abbrev Msg := (C.CheckIdx → ZMod d) × (C.HatIdx → ZMod d) × (C.UnderIdx → ZMod d) ×
  (C.UnderIdx → ZMod d)

/-- The `Z`-syndrome seen by Bob: `w` on `Ǎ`, the teleported value `τ′` on `A̲`. -/
def bobSynZ (μ : C.Msg) (τ' : C.UnderIdx → ZMod d) : C.ZIdx → ZMod d :=
  fun i => if h : C.reg i.1 = Reg.check then μ.1 ⟨i.1, h⟩
    else τ' ⟨i.1, i.2.resolve_left h⟩

/-- The `X`-syndrome seen by Bob: `c` on `Â`, the (Fourier-transformed) teleported value on `A̲`. -/
def bobSynX (μ : C.Msg) (τ' : C.UnderIdx → ZMod d) : C.XIdx → ZMod d :=
  fun i => if h : C.reg i.1 = Reg.hat then μ.2.1 ⟨i.1, h⟩
    else τ' ⟨i.1, i.2.resolve_left h⟩

/-- Restriction of an `A^m` label to `Ā`. -/
def toBar (a : Fin m → ZMod d) : C.BarIdx → ZMod d := fun i => a i.1
/-- Restriction of an `A^m` label to `A̲`. -/
def toUnder (a : Fin m → ZMod d) : C.UnderIdx → ZMod d := fun i => a i.1

end EACSSCode

/-- Generalized Bell effect vector `|β_{s,t}⟩ = d^{−1/2} ∑_x ω^{tx} |x⟩_{A̲_j} |x − s⟩_{T_j}`. -/
def bellVec (s t : ZMod d) (xτ : ZMod d × ZMod d) : ℂ :=
  if xτ.2 = xτ.1 - s then ((Real.sqrt d)⁻¹ : ℂ) * omegaPow (t * xτ.1) else 0

variable (C : EACSSCode d m)

/-- Alice's measurement branch for the message `μ`, after Bob's teleportation correction, on
`Ā × B^m × E^m × T′` (Bob's `T′` now holding `A̲`). -/
def loccAlice (σ : ZMod d × β × ε → ℂ) (μ : C.Msg) :
    (C.BarIdx → ZMod d) × (Fin m → β) × (Fin m → ε) × (C.UnderIdx → ZMod d) → ℂ :=
  fun x =>
    -- Bob's correction `Z^t X^s` on `T′`: `(Z^t X^s χ)(τ′) = ω^{t·τ′} χ(τ′ − s)`
    omegaPow (∑ j, μ.2.2.2 j * x.2.2.2 j) *
      ∑ a ∈ Finset.univ.filter (fun a : Fin m → ZMod d => C.toBar a = x.1 ∧
          ∀ i : C.CheckIdx, a i.1 = μ.1 i),
        ∑ τ : C.UnderIdx → ZMod d,
          (∏ i : C.HatIdx, star (fourier d (a i.1) (μ.2.1 i))) *
          (∏ j : C.UnderIdx, star (bellVec (μ.2.2.1 j) (μ.2.2.2 j) (a j.1, τ j))) *
          (psi1 C σ (a, x.2.1, x.2.2.1) *
            maxEnt d C.UnderIdx (τ, fun j => x.2.2.2 j - μ.2.2.1 j))

/-- Bob's `U_Λ`, controlled on `(w, T′)`: on `Ā × B^m × E^m × T′ × A′^m`. -/
def loccL (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) (μ : C.Msg) :
    (C.BarIdx → ZMod d) × (Fin m → β) × (Fin m → ε) × (C.UnderIdx → ZMod d) × (Fin m → ZMod d) →
      ℂ :=
  fun x => ∑ b'' : Fin m → β,
    msqrt (Λ x.2.2.2.2 (C.bobSynZ μ x.2.2.2.1)) x.2.1 b'' *
      loccAlice C σ μ (x.1, b'', x.2.2.1, x.2.2.2.1)

/-- Bob's `F†` on each qudit of `T′`. -/
def loccLF (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) (μ : C.Msg) :
    (C.BarIdx → ZMod d) × (Fin m → β) × (Fin m → ε) × (C.UnderIdx → ZMod d) × (Fin m → ZMod d) →
      ℂ :=
  fun x => ∑ τ'' : C.UnderIdx → ZMod d,
    (∏ j, star (fourier d (τ'' j) (x.2.2.2.1 j))) * loccL C σ Λ μ (x.1, x.2.1, x.2.2.1, τ'', x.2.2.2.2)

/-- Bob's `U_Γ`, controlled on `(c, T′)`, output `R̄`. -/
def loccG (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (μ : C.Msg) :
    (C.BarIdx → ZMod d) × (Fin m → β) × (Fin m → ε) × (C.UnderIdx → ZMod d) × (Fin m → ZMod d) ×
      (C.BarIdx → ZMod d) → ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d, ∑ b'' : Fin m → β,
    msqrt (gammaBar C Γ' x.2.2.2.2.2 (C.bobSynX μ x.2.2.2.1)) (x.2.2.2.2.1, x.2.1) (a'', b'') *
      loccLF C σ Λ μ (x.1, b'', x.2.2.1, x.2.2.2.1, a'')

/-- The final branch for the message `μ`: Bob's `F` on `T′`, the controlled-`Z̄` (`V` on `A′^m`, the
controlled phase `ω^{r·a′_Ā}`), and Alice's `F†` on each qudit of `Ā`; on
`Ā × B^m × E^m × T′ × A′^m × R̄`. -/
def loccBranch (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (μ : C.Msg) :
    (C.BarIdx → ZMod d) × (Fin m → β) × (Fin m → ε) × (C.UnderIdx → ZMod d) × (Fin m → ZMod d) ×
      (C.BarIdx → ZMod d) → ℂ :=
  fun x => ∑ u'' : C.BarIdx → ZMod d, (∏ i, star (fourier d (u'' i) (x.1 i))) *
    (omegaPow (∑ i : C.BarIdx, x.2.2.2.2.2 i * x.2.2.2.2.1 i.1) *
      ∑ τ'' : C.UnderIdx → ZMod d, (∏ j, fourier d (x.2.2.2.1 j) (τ'' j)) *
        loccG C σ Λ Γ' μ (u'', x.2.1, x.2.2.1, τ'', C.H⁻¹ *ᵥ x.2.2.2.2.1, x.2.2.2.2.2))

/-- The output state of the one-way LOCC protocol on `Ā R̄`: the mixture over the messages `μ` of
the branch states, traced over `B^m, E^m, T′, A′^m`. -/
def loccBarR (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    Matrix ((C.BarIdx → ZMod d) × (C.BarIdx → ZMod d)) ((C.BarIdx → ZMod d) × (C.BarIdx → ZMod d))
      ℂ :=
  fun ur ur' => ∑ μ : C.Msg, ∑ b : Fin m → β, ∑ e : Fin m → ε, ∑ τ' : C.UnderIdx → ZMod d,
    ∑ a' : Fin m → ZMod d,
      loccBranch C σ Λ Γ' μ (ur.1, b, e, τ', a', ur.2) *
        star (loccBranch C σ Λ Γ' μ (ur'.1, b, e, τ', a', ur'.2))

/-- The net rate of entanglement distillation `(k − ℓ) log₂ d / m`: pairs produced (`k = |Ā|`)
minus pairs consumed by the teleportation (`ℓ = |A̲|`), per copy of `σ_AB`, in ebits·log₂ d. -/
def netRate : ℝ := ((C.k : ℝ) - C.ell) * Real.logb 2 d / m

end PDPCPolar


