-- Prove2me | Definitions.hex_4b.hex_d5.Def_ModularQMA_CHSH
-- name    : ModularQMA_CHSH
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:47.101847+00:00
-- url     : https://prove2.me/theorems/4bd57724-d39b-597f-b58a-ae74806906ae
-- title:
--   CHSH projectors Π^{(θ,q)}, |ϕ_k⟩ and the setting of Lemma 16 (≈_{c,poly(δ)}, the Z-state decomposition)
-- statement:
--   $|\phi_k\rangle=\cos(k\pi/8)|0\rangle+\sin(k\pi/8)|1\rangle$ and the CHSH acceptance projectors $\Pi^{(0,0)}=\Pi^{(1,0)}=|\phi_1\rangle\langle\phi_1|\otimes|0\rangle\langle0|+|\phi_5\rangle\langle\phi_5|\otimes|1\rangle\langle1|$, $\Pi^{(0,1)}=|\phi_7\rangle\langle\phi_7|\otimes|0\rangle\langle0|+|\phi_3\rangle\langle\phi_3|\otimes|1\rangle\langle1|$, $\Pi^{(1,1)}=|\phi_3\rangle\langle\phi_3|\otimes|0\rangle\langle0|+|\phi_7\rangle\langle\phi_7|\otimes|1\rangle\langle1|$ on $B,X$ (p. 14). The hypotheses of Lemma 16 for families of states $\rho^{(0)},\rho^{(1)}$ on $Z B X$ ($X$ classical): $\mathrm{Tr}_X\rho^{(0)}\approx_c\mathrm{Tr}_X\rho^{(1)}$ and CHSH score $\ge\cos^2(\pi/8)-\delta$. $\approx_{c,\mathrm{poly}(\delta)}$ with constants $C,c>0$: advantage $\le C\delta^c+\mathrm{negl}(\lambda)$. The Z-state decomposition of the proof of Lemma 16: $\rho^{(0)}\approx_{\mathrm{poly}(\delta)}\sigma^{(0,0)}\otimes|0\rangle\langle0|\otimes|0\rangle\langle0|+\sigma^{(0,1)}\otimes|1\rangle\langle1|\otimes|1\rangle\langle1|$ and $\rho^{(1)}\approx_{\mathrm{poly}(\delta)}\sigma^{(1,0)}\otimes|+\rangle\langle+|\otimes|0\rangle\langle0|+\sigma^{(1,1)}\otimes|-\rangle\langle-|\otimes|1\rangle\langle1|$ in symmetric trace distance $\le C\delta^c$. The two sides of Lemma 16.
--
--   **Formalization Note** The "$+\mathrm{negl}(\lambda)$" in $\approx_{c,\mathrm{poly}(\delta)}$ is needed because the hypothesis $\approx_c$ gives only negligible, not zero, advantage.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Proof of Lemma 15 and Lemma 16, pp. 14–15

import Mathlib
import Definitions.hex_2a.hex_27.Def_ModularQMA_Basics

set_option autoImplicit false

/-!
# CHSH projectors and the setting of Lemma 16

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, proof of Lemma 15 (p. 14: `|ϕ_k⟩`, the CHSH
acceptance projectors `Π^{(θ,q)}_{B,X}`), Lemma 16 and its proof (pp. 14–15: `≈_{c,poly(δ)}`,
the states `σ^{(θ,x)}_Z`).

Registers: `Z` is the first `nZ` qubits, `B` the next qubit, `X` the last qubit (classical), and
for the conclusion of Lemma 16 a further classical qubit `T`.
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main

/-- `|ϕ_k⟩ = cos(kπ/8)|0⟩ + sin(kπ/8)|1⟩` (p. 14). -/
def phiKet (k : ℕ) : Ket 1 :=
  WithLp.toLp 2 fun y => if y 0 then (Real.sin (k * Real.pi / 8) : ℂ)
    else (Real.cos (k * Real.pi / 8) : ℂ)

/-- `|ϕ⟩⟨ϕ|_B ⊗ |x⟩⟨x|_X` on the two qubits `B X`. -/
def bxTerm (k : ℕ) (x : Bool) : Matrix (Basis 2) (Basis 2) ℂ :=
  Matrix.of fun y z => pureDM (phiKet k) (fun _ => y 0) (fun _ => z 0) *
    (if y 1 = x ∧ z 1 = x then 1 else 0)

/-- The CHSH acceptance projectors `Π^{(θ,q)}_{B,X}` (p. 14), `θ` Alice's question and `q` Bob's:
`Π^{(0,0)} = Π^{(1,0)} = |ϕ₁⟩⟨ϕ₁| ⊗ |0⟩⟨0| + |ϕ₅⟩⟨ϕ₅| ⊗ |1⟩⟨1|`,
`Π^{(0,1)} = |ϕ₇⟩⟨ϕ₇| ⊗ |0⟩⟨0| + |ϕ₃⟩⟨ϕ₃| ⊗ |1⟩⟨1|`,
`Π^{(1,1)} = |ϕ₃⟩⟨ϕ₃| ⊗ |0⟩⟨0| + |ϕ₇⟩⟨ϕ₇| ⊗ |1⟩⟨1|`. -/
def chshProj : Bool → Bool → Matrix (Basis 2) (Basis 2) ℂ
  | false, false => bxTerm 1 false + bxTerm 5 true
  | false, true => bxTerm 7 false + bxTerm 3 true
  | true, false => bxTerm 1 false + bxTerm 5 true
  | true, true => bxTerm 3 false + bxTerm 7 true

/-- `Id_Z ⊗ Π_{B,X}` on `nZ + 2` qubits. -/
def onBX {nZ : ℕ} (P : Matrix (Basis 2) (Basis 2) ℂ) :
    Matrix (Basis (nZ + 2)) (Basis (nZ + 2)) ℂ :=
  Matrix.of fun y z => if fstPart y = fstPart z then P (sndPart y) (sndPart z) else 0

/-- The register `X` (the last qubit) is classical: `ρ` is block diagonal in `X`. -/
def XClassical {nZ : ℕ} (ρ : Matrix (Basis (nZ + 2)) (Basis (nZ + 2)) ℂ) : Prop :=
  ∀ y z, y (Fin.last (nZ + 1)) ≠ z (Fin.last (nZ + 1)) → ρ y z = 0

/-- `Tr_X ρ` on `Z B`. -/
def trX {nZ : ℕ} (ρ : Matrix (Basis (nZ + 2)) (Basis (nZ + 2)) ℂ) :
    Matrix (Basis (nZ + 1)) (Basis (nZ + 1)) ℂ :=
  ptraceSnd (a := nZ + 1) (b := 1) ρ

/-- The CHSH score `¼Tr(Π^{(0,0)}ρ⁽⁰⁾) + ¼Tr(Π^{(0,1)}ρ⁽⁰⁾) + ¼Tr(Π^{(1,0)}ρ⁽¹⁾) + ¼Tr(Π^{(1,1)}ρ⁽¹⁾)`. -/
def chshScore {nZ : ℕ} (ρ0 ρ1 : Matrix (Basis (nZ + 2)) (Basis (nZ + 2)) ℂ) : ℝ :=
  (1 / 4 : ℝ) * (((onBX (chshProj false false) * ρ0).trace).re +
    ((onBX (chshProj false true) * ρ0).trace).re +
    ((onBX (chshProj true false) * ρ1).trace).re +
    ((onBX (chshProj true true) * ρ1).trace).re)

/-- The hypotheses of Lemma 16 for families of states `ρ⁽⁰⁾_λ, ρ⁽¹⁾_λ` on `Z B X` and
`δ(λ) ≥ 0`: both are states with `X` classical, `Tr_X ρ⁽⁰⁾ ≈c Tr_X ρ⁽¹⁾`, and the CHSH score is at
least `cos²(π/8) − δ(λ)`. -/
structure L16Setting (nZ : ℕ → ℕ)
    (ρ0 ρ1 : (lam : ℕ) → Matrix (Basis (nZ lam + 2)) (Basis (nZ lam + 2)) ℂ)
    (δ : ℕ → ℝ) : Prop where
  dens0 : ∀ lam, IsDensity (ρ0 lam)
  dens1 : ∀ lam, IsDensity (ρ1 lam)
  cl0 : ∀ lam, XClassical (ρ0 lam)
  cl1 : ∀ lam, XClassical (ρ1 lam)
  delta_nonneg : ∀ lam, 0 ≤ δ lam
  indist : CompIndist (k := fun lam => nZ lam + 1) (fun lam => trX (ρ0 lam))
    (fun lam => trX (ρ1 lam))
  score : ∀ lam, Real.cos (Real.pi / 8) ^ 2 - δ lam ≤ chshScore (ρ0 lam) (ρ1 lam)

/-- `ρ_λ ≈_{c,poly(δ)} σ_λ`: there are constants `C, c > 0` (given) such that every non-uniform
QPT distinguisher has advantage at most `C·δ(λ)^c + negl(λ)`. -/
def CompIndistPolyWith {k : ℕ → ℕ} (C c : ℝ)
    (ρ σ : (lam : ℕ) → Matrix (Basis (k lam)) (Basis (k lam)) ℂ) (δ : ℕ → ℝ) : Prop :=
  ∀ D : (lam : ℕ) → QDist (k lam), IsQPTDist D → ∃ μ : ℕ → ℝ, Negligible μ ∧
    ∀ lam, |(D lam).accept (ρ lam) - (D lam).accept (σ lam)| ≤ C * δ lam ^ c + μ lam

/-- `|b⟩⟨b|` on one qubit. -/
def bitDM (b : Bool) : Matrix (Basis 1) (Basis 1) ℂ := basisDM (fun _ => b)

/-- `σ_Z ⊗ |β⟩⟨β|_B ⊗ |x⟩⟨x|_X` with `|β⟩` a single-qubit state. -/
def zbx {nZ : ℕ} (σ : Matrix (Basis nZ) (Basis nZ) ℂ) (β : Matrix (Basis 1) (Basis 1) ℂ)
    (x : Bool) : Matrix (Basis (nZ + 2)) (Basis (nZ + 2)) ℂ :=
  tensorDM σ (tensorDM β (bitDM x))

/-- The Z-state decomposition in the proof of Lemma 16 (p. 15), with constants `C, c`:
`ρ⁽⁰⁾ ≈_{poly(δ)} σ^{(0,0)} ⊗ |0⟩⟨0|_B ⊗ |0⟩⟨0|_X + σ^{(0,1)} ⊗ |1⟩⟨1|_B ⊗ |1⟩⟨1|_X` and
`ρ⁽¹⁾ ≈_{poly(δ)} σ^{(1,0)} ⊗ |+⟩⟨+|_B ⊗ |0⟩⟨0|_X + σ^{(1,1)} ⊗ |−⟩⟨−|_B ⊗ |1⟩⟨1|_X` in trace
distance `≤ C·δ(λ)^c` (`tdSym`), for subnormalized states `σ^{(θ,x)}_Z`. -/
def ZDecomp (C c : ℝ) (nZ : ℕ → ℕ)
    (ρ0 ρ1 : (lam : ℕ) → Matrix (Basis (nZ lam + 2)) (Basis (nZ lam + 2)) ℂ) (δ : ℕ → ℝ)
    (σ : Bool → Bool → (lam : ℕ) → Matrix (Basis (nZ lam)) (Basis (nZ lam)) ℂ) : Prop :=
  (∀ θ x lam, (σ θ x lam).PosSemidef) ∧ ∀ lam,
    tdSym (ρ0 lam) (zbx (σ false false lam) (bitDM false) false +
      zbx (σ false true lam) (bitDM true) true) ≤ C * δ lam ^ c ∧
    tdSym (ρ1 lam) (zbx (σ true false lam) (conjM hadM (bitDM false)) false +
      zbx (σ true true lam) (conjM hadM (bitDM true)) true) ≤ C * δ lam ^ c

/-- The left side of Lemma 16: `½ρ⁽⁰⁾ ⊗ |0⟩⟨0|_T + ½ρ⁽¹⁾ ⊗ |1⟩⟨1|_T`. -/
def l16Left {nZ : ℕ} (ρ0 ρ1 : Matrix (Basis (nZ + 2)) (Basis (nZ + 2)) ℂ) :
    Matrix (Basis (nZ + 2 + 1)) (Basis (nZ + 2 + 1)) ℂ :=
  (1 / 2 : ℂ) • tensorDM ρ0 (bitDM false) + (1 / 2 : ℂ) • tensorDM ρ1 (bitDM true)

/-- The right side of Lemma 16:
`σ_Z ⊗ ¼ Σ_{x,θ} (H^θ|x⟩⟨x|H^θ)_B ⊗ |x⟩⟨x|_X ⊗ |θ⟩⟨θ|_T`. -/
def l16Right {nZ : ℕ} (σ : Matrix (Basis nZ) (Basis nZ) ℂ) :
    Matrix (Basis (nZ + 2 + 1)) (Basis (nZ + 2 + 1)) ℂ :=
  ∑ x : Bool, ∑ θ : Bool, (1 / 4 : ℂ) •
    tensorDM (zbx σ (conjM (if θ then hadM else 1) (bitDM x)) x) (bitDM θ)

end ModularQMA

end


