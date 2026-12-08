-- Prove2me | Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
-- name    : PDPCPolar_EACSS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:52.803482+00:00
-- url     : https://prove2.me/theorems/b5f9271e-5726-5d26-b694-c80da2cd1e49
-- title:
--   EACSS codes, the distillation circuit $W U_\Gamma U_\Lambda V$ of Theorem 1, hypotheses (18)-(19), and the decoder POVMs and errors (49)-(55)
-- statement:
--   An $m$-qudit **EACSS code** over $\mathbb F_d$ is a matrix $H\in\mathbb F_d^{m\times m}$ (invertible where used) together with the register $\bar A$, $\check A$, $\hat A$ or $\underline A$ of each output of the syndrome extraction unitary $V=\sum_z|Hz\rangle\langle z|$; $k,s_z,s_x,\ell$ are the register sizes, $G=(H^T)^{-1}$, $H_Zz=(Hz)_{\check A\cup\underline A}$, $G_Xx=(Gx)_{\hat A\cup\underline A}$, $f(x)=(Gx)_{\bar A}$ (Sec. 2.2).
--
--   For a purification $|\sigma\rangle_{ABE}$ of $\sigma_{AB}$ and POVM families $\Lambda_{B^m}(z;y)$, $\Gamma'_{A'^mB^m}(x;y)$:
--   * (18): $\sum_z\operatorname{Tr}[(|z\rangle\langle z|\otimes\Lambda(z,H_Zz))\sigma_{AB}^{\otimes m}]$ (`succZ`); (19): $\sum_xd^{-m}\operatorname{Tr}[\Gamma'(x;G_Xx)Z^{-x}_{A'^m}\sigma^{\otimes m}_{A'B}Z^{x}_{A'^m}]$ (`succX`).
--   * $\Gamma(z^k;y)=\sum_{x:f(x)=z^k}\Gamma'(x;y)$ (20).
--   * The circuit (Figure 1): $V$; $U_\Lambda$ (22), $|w\rangle_{\check A}|y\rangle_{\underline A}|\psi\rangle|0\rangle_{A'^m}\mapsto\sum_x|w\rangle|y\rangle\sqrt{\Lambda(x;w\|y)}|\psi\rangle|x\rangle$; $F^\dagger$ on $\hat A\cup\underline A$, $U_\Gamma$ ($|v\rangle|\psi\rangle|0\rangle_{\bar R}\mapsto\sum_r|v\rangle\sqrt{\Gamma(r;v_{\hat A\cup\underline A})}|\psi\rangle|r\rangle$), $F$ on $\hat A\cup\underline A$; and $W$ = ($V$ on $A'^m$, the controlled phase $|r\rangle_{\bar R}|a'\rangle\mapsto\omega^{r\cdot a'_{\bar A}}|r\rangle|a'\rangle$ from $\bar R$ to $\bar A'$, $F^\dagger$ on each qudit of $\bar A$). $|\Psi\rangle=WU_\Gamma U_\Lambda V|\sigma\rangle^{\otimes m}|0\rangle_{A'^m}|0\rangle_{\bar R}$, $\Psi_{\bar A\bar R}$ its reduced state, and `outFid` $=F(\Phi_{\bar A\bar R},\Psi_{\bar A\bar R})$.
--   * Decoders $\{\Lambda^{(y)}_w\}$ on $B^m$ ($y\in\mathbb F_d^{F_Z}$, $w\in\mathbb F_d^{G_A}$) and $\{\Gamma^{(y)}_w\}$ on $A'^mB^m$ ($y\in\mathbb F_d^{F_X}$, $w\in\mathbb F_d^{G_P}$), $F_Z=\check A\cup\underline A$, $G_A=\bar A\cup\hat A$, $F_X=\hat A\cup\underline A$, $G_P=\bar A\cup\check A$; their average errors $\bar P_{e,Z}$ (49) and $\bar P_{e,X}$ (54); the POVMs (50) $\Lambda_{B^m}(k;y)=\Lambda^{(y)}_{(Hk)_{G_A}}$ if $H_Zk=y$ (else 0) and (55) $\Gamma'(x;y)=\Gamma^{(y)}_{(Gx)_{G_P}}$ if $G_Xx=y$ (else 0), the latter used negated, $\Gamma'(-x;-y)$ (p. 13).
--
--   **Formalization Note.** The register of each output is a labelling, which covers the paper's contiguous order and the interleaved registers (47) of the polar code (p. 12: a permutation of the outputs of $V$ puts them in code order without changing the code). Every operation acts on a vector by an explicit formula; ancillas in $|0\rangle$ are created by the coherent implementations. $W$ is fixed as in the proof of Theorem 1 (p. 8: "apply $V$ to $A'^m$ and then a controlled phase operation from $\bar R$ to $\bar A'$"). $p_k\phi_B(k)$ of (49) is the unnormalized $\otimes_t\langle k_t|\sigma_{AB}|k_t\rangle$, so no division occurs.
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Sec. 2.2, p. 4; Sec. 3.1, Eqs. (18)-(22), p. 7; Figure 1, p. 3; proof of Theorem 1, Eqs. (24)-(31), p. 8; Eqs. (49)-(56), pp. 12-13

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder

noncomputable section

namespace PDPCPolar

/-!
# Entanglement-assisted CSS codes, the distillation circuit `W U_Γ U_Λ V` of Theorem 1, the
# decoder hypotheses (18)–(19), and the decoder-defined POVMs (49)–(56)

arXiv:2610.03674v1, Sec. 2.2 (p. 4), Sec. 3.1 (Eqs. (18)–(22), p. 7, Figure 1, p. 3), proof of
Theorem 1 (Eqs. (24)–(31), p. 8), Secs. 4.5–4.7 (Eqs. (47)–(56), pp. 11–13).

**Code.** An `m`-qudit EACSS code is an invertible `H ∈ F_d^{m×m}` together with the assignment of
the `m` outputs of the syndrome extraction unitary `V = ∑_z |Hz⟩⟨z|` to the four registers
`Ā, Ǎ, Â, A̲` (`reg : Fin m → Reg`). The paper lists the registers contiguously (first `k` outputs
`Ā`, next `s_z` `Ǎ`, next `s_x` `Â`, last `ℓ` `A̲`) and notes (p. 12) that a permutation of the
outputs of `V` puts interleaved registers into that order without changing the code; a labelling
covers both. `k, s_z, s_x, ℓ` are the register sizes. `G = (H^T)^{−1}`. The `Z`-type syndrome is
`H_Z z = (Hz)` on `Ǎ ∪ A̲` (`ZIdx`), the `X`-type syndrome `G_X x = (Gx)` on `Â ∪ A̲` (`XIdx`), and
`f(x) = (Gx)` on `Ā`.

**Systems.** `A^m` and `Bob's A′^m` are indexed by `Fin m → F_d`, `B^m` by `Fin m → β`, `E^m` by
`Fin m → ε`, and `R̄` (k qudits, paired with `Ā`) by `BarIdx → F_d`. `|σ⟩_ABE` is a purification
of `σ_AB`; `sigmaPow σ = |σ⟩^{⊗m}`, `sigmaABPow σ = σ_AB^{⊗m}`.

**Circuit** (Figure 1; every step is a fixed operation, applied to `|σ⟩^{⊗m} |0⟩_{A′^m} |0⟩_R̄`;
an ancilla in `|0⟩` is written by the coherent implementations, so it is not carried before it is
used):
1. `psi1 = V |σ⟩^{⊗m}`: `(Vψ)(a) = ψ(H^{−1} a)`.
2. `psi2 = U_Λ psi1` (22): `|w⟩_Ǎ|y⟩_A̲|ψ⟩_{B^m}|0⟩_{A′^m} ↦ ∑_x |w⟩|y⟩ √Λ(x; w‖y) |ψ⟩ |x⟩_{A′^m}`,
   controlled on the standard basis of `Ǎ ∪ A̲` (the syndrome slot of `Λ`).
3. `F†` on each qudit of `Â ∪ A̲`, then `U_Γ`: `|v⟩ |ψ⟩_{A′^mB^m} |0⟩_R̄ ↦ ∑_r |v⟩ √Γ(r; v_X) |ψ⟩ |r⟩_R̄`
   with `Γ(z^k; y) = ∑_{x : f(x) = z^k} Γ′(x; y)` (20), controlled on the standard basis of
   `Â ∪ A̲`, then `F` on each qudit of `Â ∪ A̲` (Figure 1).
4. `W`: `V` on `A′^m`, the controlled phase `|r⟩_R̄ |a′⟩_{A′^m} ↦ ω^{r · a′_Ā} |r⟩|a′⟩` from `R̄` to
   `Ā′` (the controlled-`Z̄`, p. 8: "apply `V` to `A′^m` and then a controlled phase operation from
   `R̄` to `Ā′`"), and `F†` on each qudit of `Ā`.
`Psi` is `|Ψ⟩ = W U_Γ U_Λ V |σ⟩^{⊗m} |0⟩_{A′^m} |0⟩_R̄`; `margBarR` its reduced state on `Ā R̄`.

**Hypotheses** (18) `succZ ≥ 1 − ε_Z` and (19) `succX ≥ 1 − ε_X`.

**Decoders** (Secs. 4.6–4.7): families of POVMs `Λ^{(y)}_w` on `B^m` (`y ∈ F_d^{F_Z}`, `w ∈ F_d^{G_A}`)
and `Γ^{(y)}_w` on `A′^mB^m` (`y ∈ F_d^{F_X}`, `w ∈ F_d^{G_P}`), with `F_Z = Ǎ ∪ A̲`,
`G_A = Ā ∪ Â`, `F_X = Â ∪ A̲`, `G_P = Ā ∪ Ǎ`; their average errors (49), (54) and the POVMs (50), (55)
of Theorem 1, the phase POVMs used negated, `Γ′(−x; −y)` (p. 13).
-/

/-- The four registers of an EACSS code: `Ā` (`bar`), `Ǎ` (`check`), `Â` (`hat`), `A̲` (`under`). -/
inductive Reg
  | bar
  | check
  | hat
  | under
  deriving DecidableEq

/-- An `m`-qudit EACSS code over `F_d`: the matrix `H` of `V = ∑_z |Hz⟩⟨z|` and the register of
each output of `V`. (Invertibility of `H` is a hypothesis where it is used.) -/
structure EACSSCode (d m : ℕ) where
  /-- The matrix `H ∈ F_d^{m×m}`. -/
  H : Matrix (Fin m) (Fin m) (ZMod d)
  /-- The register `Ā, Ǎ, Â` or `A̲` of each output of `V`. -/
  reg : Fin m → Reg

variable {d : ℕ} [NeZero d] {m : ℕ}

namespace EACSSCode

variable (C : EACSSCode d m)

/-- `G = (H^T)^{−1}`. -/
def G : Matrix (Fin m) (Fin m) (ZMod d) := (C.Hᵀ)⁻¹

/-- Positions of `Ā`. -/
abbrev BarIdx := {i : Fin m // C.reg i = Reg.bar}
/-- Positions of the other registers `Ǎ ∪ Â ∪ A̲`. -/
abbrev RestIdx := {i : Fin m // C.reg i ≠ Reg.bar}
/-- Positions of `Ǎ`. -/
abbrev CheckIdx := {i : Fin m // C.reg i = Reg.check}
/-- Positions of `Â`. -/
abbrev HatIdx := {i : Fin m // C.reg i = Reg.hat}
/-- Positions of `A̲`. -/
abbrev UnderIdx := {i : Fin m // C.reg i = Reg.under}
/-- `Z`-syndrome positions `Ǎ ∪ A̲` (the frozen set `F_Z` of Sec. 4.5). -/
abbrev ZIdx := {i : Fin m // C.reg i = Reg.check ∨ C.reg i = Reg.under}
/-- `X`-syndrome positions `Â ∪ A̲` (the frozen set `F_X` of Sec. 4.5). -/
abbrev XIdx := {i : Fin m // C.reg i = Reg.hat ∨ C.reg i = Reg.under}
/-- `G_A = Ā ∪ Â`, the complement of `F_Z`. -/
abbrev GAIdx := {i : Fin m // C.reg i = Reg.bar ∨ C.reg i = Reg.hat}
/-- `G_P = Ā ∪ Ǎ`, the complement of `F_X`. -/
abbrev GPIdx := {i : Fin m // C.reg i = Reg.bar ∨ C.reg i = Reg.check}

/-- `k = |Ā|`. -/
def k : ℕ := Fintype.card C.BarIdx
/-- `s_z = |Ǎ|`. -/
def sz : ℕ := Fintype.card C.CheckIdx
/-- `s_x = |Â|`. -/
def sx : ℕ := Fintype.card C.HatIdx
/-- `ℓ = |A̲|`. -/
def ell : ℕ := Fintype.card C.UnderIdx

/-- `Z`-type syndrome `H_Z z` (the rows of `H` in `Ǎ ∪ A̲`). -/
def HZ (z : Fin m → ZMod d) : C.ZIdx → ZMod d := fun i => (C.H *ᵥ z) i.1
/-- `X`-type syndrome `G_X x` (the rows of `G` in `Â ∪ A̲`). -/
def GX (x : Fin m → ZMod d) : C.XIdx → ZMod d := fun i => (C.G *ᵥ x) i.1
/-- `f(x) = (Gx)_Ā`. -/
def fbar (x : Fin m → ZMod d) : C.BarIdx → ZMod d := fun i => (C.G *ᵥ x) i.1

/-- The standard-basis value of `Ǎ ∪ A̲` in an `A^m` basis label (the control of `U_Λ`). -/
def synZ (a : Fin m → ZMod d) : C.ZIdx → ZMod d := fun i => a i.1
/-- The value of `Â ∪ A̲` in an `A^m` basis label (the control of `U_Γ`). -/
def synX (a : Fin m → ZMod d) : C.XIdx → ZMod d := fun i => a i.1

/-- Merge a value of `Ā` and a value of the other registers into an `A^m` basis label. -/
def merge (u : C.BarIdx → ZMod d) (w : C.RestIdx → ZMod d) : Fin m → ZMod d :=
  fun i => if h : C.reg i = Reg.bar then u ⟨i, h⟩ else w ⟨i, h⟩

/-- Indicator of the `X`-syndrome positions `Â ∪ A̲`. -/
def inX (i : Fin m) : Prop := C.reg i = Reg.hat ∨ C.reg i = Reg.under

instance : DecidablePred C.inX := fun i => by unfold inX; infer_instance

/-- Indicator of `Ā`. -/
def inBar (i : Fin m) : Prop := C.reg i = Reg.bar

instance : DecidablePred C.inBar := fun i => by unfold inBar; infer_instance

end EACSSCode

/-- The single-qudit operator `U` applied to each qudit `t` of `A^m` with `S t`, the identity on
the others. -/
def siteOp (S : Fin m → Prop) [DecidablePred S] (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Fin m → ZMod d) (Fin m → ZMod d) ℂ :=
  fun a a' => ∏ t, if S t then U (a t) (a' t) else if a t = a' t then 1 else 0

section Circuit

variable {β ε : Type} [Fintype β] [DecidableEq β] [Fintype ε] [DecidableEq ε]

/-- `|σ⟩^{⊗m}` on `A^m B^m E^m`. -/
def sigmaPow (σ : ZMod d × β × ε → ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) → ℂ :=
  fun abe => ∏ t, σ (abe.1 t, abe.2.1 t, abe.2.2 t)

/-- `σ_AB^{⊗m} = Tr_{E^m} |σ⟩⟨σ|^{⊗m}` on `A^m B^m`. -/
def sigmaABPow (σ : ZMod d × β × ε → ℂ) :
    Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ :=
  traceOutE (sigmaPow (m := m) σ)

/-- `Z^{x^m} S Z^{−x^m}` with `Z^{x^m}` acting on the `F_d^m` factor; for `S = σ_{A′B}^{⊗m}` this is
`W_P^{⊗m}(x^m)` (Sec. 4.2), and (19) uses `x ↦ −x`. -/
def zConjPow {κ : Type} (x : Fin m → ZMod d) (S : Matrix ((Fin m → ZMod d) × κ)
    ((Fin m → ZMod d) × κ) ℂ) : Matrix ((Fin m → ZMod d) × κ) ((Fin m → ZMod d) × κ) ℂ :=
  fun ab ab' => omegaPow (dotF x ab.1) * S ab ab' * omegaPow (-(dotF x ab'.1))

variable (C : EACSSCode d m)

/-- Left side of (18): `∑_z Tr[(|z⟩⟨z|_{A^m} ⊗ Λ_{B^m}(z, H_Z z)) σ_AB^{⊗m}]`. -/
def succZ (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) : ℝ :=
  (∑ z : Fin m → ZMod d, ∑ b : Fin m → β, ∑ b' : Fin m → β,
    Λ z (C.HZ z) b b' * sigmaABPow σ (z, b') (z, b)).re

/-- Left side of (19): `∑_x d^{−m} Tr[Γ′_{A′^mB^m}(x; G_X x) Z^{−x}_{A′^m} σ^{⊗m}_{A′B} Z^{x}_{A′^m}]`. -/
def succX (σ : ZMod d × β × ε → ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) : ℝ :=
  ∑ x : Fin m → ZMod d, (1 / (d : ℝ) ^ m) *
    ((Γ' x (C.GX x) * zConjPow (-x) (sigmaABPow σ)).trace).re

/-- The POVM `Γ(z^k; y) = ∑_{x : f(x) = z^k} Γ′(x; y)` (20). -/
def gammaBar
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (r : C.BarIdx → ZMod d) (y : C.XIdx → ZMod d) :
    Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => C.fbar x = r), Γ' x y

/-- `V |σ⟩^{⊗m}` (24): `(Vψ)(a) = ψ(H^{−1} a)`. -/
def psi1 (σ : ZMod d × β × ε → ℂ) : (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) → ℂ :=
  fun abe => sigmaPow σ (C.H⁻¹ *ᵥ abe.1, abe.2.1, abe.2.2)

/-- `U_Λ V |σ⟩^{⊗m} |0⟩_{A′^m}` (22), (25), on `A^m B^m E^m A′^m`. -/
def psi2 (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) × (Fin m → ZMod d) → ℂ :=
  fun x => ∑ b'' : Fin m → β,
    msqrt (Λ x.2.2.2 (C.synZ x.1)) x.2.1 b'' * psi1 C σ (x.1, b'', x.2.2.1)

/-- After `U_Λ`: `F†` on each qudit of `Â ∪ A̲` (Figure 1). -/
def psi3a (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) × (Fin m → ZMod d) → ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d,
    siteOp C.inX (fourier d)ᴴ x.1 a'' * psi2 C σ Λ (a'', x.2.1, x.2.2.1, x.2.2.2)

/-- `U_Γ` (coherent implementation of `Γ` (20) on `A′^mB^m`, output `R̄`, controlled on the
standard basis of `Â ∪ A̲`), on `A^m B^m E^m A′^m R̄`. -/
def psi3b (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d, ∑ b'' : Fin m → β,
    msqrt (gammaBar C Γ' x.2.2.2.2 (C.synX x.1)) (x.2.2.2.1, x.2.1) (a'', b'') *
      psi3a C σ Λ (x.1, b'', x.2.2.1, a'')

/-- `F` on each qudit of `Â ∪ A̲` after `U_Γ` (Figure 1): `U_Γ U_Λ V |σ⟩^{⊗m}|0⟩|0⟩`. -/
def psi3 (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d,
    siteOp C.inX (fourier d) x.1 a'' * psi3b C σ Λ Γ' (a'', x.2)

/-- `|Ψ⟩ = W U_Γ U_Λ V |σ⟩^{⊗m} |0⟩_{A′^m} |0⟩_R̄` (p. 7), with `W` = (`V` on `A′^m`, then the
controlled phase `ω^{r · a′_Ā}` from `R̄` to `Ā′`, then `F†` on each qudit of `Ā`). -/
def Psi (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ :=
  fun x => ∑ a'' : Fin m → ZMod d, siteOp C.inBar (fourier d)ᴴ x.1 a'' *
    (omegaPow (∑ i : C.BarIdx, x.2.2.2.2 i * x.2.2.2.1 i.1) *
      psi3 C σ Λ Γ' (a'', x.2.1, x.2.2.1, C.H⁻¹ *ᵥ x.2.2.2.1, x.2.2.2.2))

/-- The reduced state `Ψ_{ĀR̄}` of a vector on `A^m B^m E^m A′^m R̄`. -/
def margBarR
    (Ψ : (Fin m → ZMod d) × (Fin m → β) × (Fin m → ε) × (Fin m → ZMod d) × (C.BarIdx → ZMod d) →
      ℂ) :
    Matrix ((C.BarIdx → ZMod d) × (C.BarIdx → ZMod d)) ((C.BarIdx → ZMod d) × (C.BarIdx → ZMod d))
      ℂ :=
  fun ur ur' => ∑ w : C.RestIdx → ZMod d, ∑ b : Fin m → β, ∑ e : Fin m → ε,
    ∑ a' : Fin m → ZMod d,
      Ψ (C.merge ur.1 w, b, e, a', ur.2) * star (Ψ (C.merge ur'.1 w, b, e, a', ur'.2))

/-- The fidelity `F(Φ_{ĀR̄}, Ψ_{ĀR̄})` of the output of the scheme with the maximally entangled
state of `k = |Ā|` qudit pairs (root fidelity). -/
def outFid (σ : ZMod d × β × ε → ℂ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) : ℝ :=
  rootFid (pureDens (maxEnt d C.BarIdx)) (margBarR C (Psi C σ Λ Γ'))

/-! ### Decoders for the transformed amplitude and phase information (Secs. 4.6–4.7) -/

/-- `ρ_{B^m}(k^m) = p_{k^m} ϕ_B(k^m) = ⊗_t ⟨k_t|_A σ_AB |k_t⟩_A` (unnormalized). -/
def rhoBPow (σ : ZMod d × β × ε → ℂ) (k : Fin m → ZMod d) : Matrix (Fin m → β) (Fin m → β) ℂ :=
  fun b b' => sigmaABPow σ (k, b) (k, b')

/-- `(Hk)_{G_A}`. -/
def restrGA (u : Fin m → ZMod d) : C.GAIdx → ZMod d := fun i => u i.1
/-- `(Gx)_{G_P}`. -/
def restrGP (v : Fin m → ZMod d) : C.GPIdx → ZMod d := fun i => v i.1

/-- Average error (49): `P̄_{e,Z} = ∑_k p_{k} Tr[(I − Λ^{(H_Z k)}_{(Hk)_{G_A}}) ϕ_B(k)]`. -/
def PeZ (σ : ZMod d × β × ε → ℂ)
    (Λdec : (C.ZIdx → ZMod d) → (C.GAIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) : ℝ :=
  ∑ k : Fin m → ZMod d,
    (((1 - Λdec (C.HZ k) (restrGA C (C.H *ᵥ k))) * rhoBPow σ k).trace).re

/-- Average error (54): `P̄_{e,X} = ∑_x d^{−m} Tr[(I − Γ^{(G_X x)}_{(Gx)_{G_P}}) W_P^{⊗m}(x)]`,
`W_P^{⊗m}(x) = Z^x_{A′^m} σ^{⊗m}_{A′B} Z^{−x}_{A′^m}`. -/
def PeX (σ : ZMod d × β × ε → ℂ)
    (Γdec : (C.XIdx → ZMod d) → (C.GPIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) : ℝ :=
  ∑ x : Fin m → ZMod d, (1 / (d : ℝ) ^ m) *
    (((1 - Γdec (C.GX x) (restrGP C (C.G *ᵥ x))) * zConjPow x (sigmaABPow σ)).trace).re

/-- The POVMs (50) of Theorem 1 defined by an amplitude decoder:
`Λ_{B^m}(k; y) = Λ^{(y)}_{(Hk)_{G_A}}` if `H_Z k = y`, else `0`. -/
def lamOfDec
    (Λdec : (C.ZIdx → ZMod d) → (C.GAIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ) :
    (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ :=
  fun k y => if C.HZ k = y then Λdec y (restrGA C (C.H *ᵥ k)) else 0

/-- The POVMs (55) defined by a phase decoder:
`Γ′(x; y) = Γ^{(y)}_{(Gx)_{G_P}}` if `G_X x = y`, else `0`. -/
def gamOfDec
    (Γdec : (C.XIdx → ZMod d) → (C.GPIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ :=
  fun x y => if C.GX x = y then Γdec y (restrGP C (C.G *ᵥ x)) else 0

/-- The negated phase POVMs `Γ′(−x; −y)` used in Theorem 1 (p. 13: Theorem 1 needs the success
probability on `Z^{−x} σ^{⊗m} Z^{x} = W_P^{⊗m}(−x)`). -/
def gamOfDecNeg
    (Γdec : (C.XIdx → ZMod d) → (C.GPIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ) :
    (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ :=
  fun x y => gamOfDec C Γdec (-x) (-y)

end Circuit

end PDPCPolar


