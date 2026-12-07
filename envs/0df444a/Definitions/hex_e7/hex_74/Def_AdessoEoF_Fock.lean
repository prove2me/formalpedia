-- Prove2me | Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock
-- name    : AdessoEoF_Fock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:54.997095+00:00
-- url     : https://prove2.me/theorems/e7749ca4-ea0d-53a1-93c4-f2e40b77958c
-- title:
--   Bosonic modes: ladder operators, energy, the EPR observable $\hat D_t$, moments and covariance matrices
-- statement:
--   A system of modes $M$ has Fock basis $|x\rangle$, $x:M\to\mathbb N$; a bipartite system with Alice's modes $M_A$ and Bob's modes $M_B$ has basis $(M_A\to\mathbb N)\times(M_B\to\mathbb N)$, and the two-mode system has one mode on each side.
--
--   1. Ladder operators act on coefficients by $(a_jf)(x)=\sqrt{x_j+1}\,f(x+e_j)$ and $(a_j^\dagger f)(x)=\sqrt{x_j}\,f(x-e_j)$; quadratures $x=(a+a^\dagger)/\sqrt2$, $p=(a-a^\dagger)/(i\sqrt2)$, so the vacuum covariance is $I/2$.
--   2. The mean energy of a vector or a density matrix is its expected total photon number; a state has finite mean energy when it is finite.
--   3. For $0<t\le1$, $\hat D_t=(ta-b^\dagger)^\dagger(ta-b^\dagger)$ (Eq. (3)), with $\langle\hat D_t\rangle_\psi=\|(ta-b^\dagger)\psi\|^2$ and $\mathrm{Tr}(\rho\hat D_t)$; the roles of $a$ and $b$ may be exchanged.
--   4. First moments $d_r=\mathrm{Tr}(\rho R_r)$ and the covariance matrix $V_{rs}=\mathrm{Tr}(\rho\{R_r-d_r,R_s-d_s\})/2$ of a family of quadratures, in the order $(x_A,p_A,x_B,p_B)$ for a pair of modes.
--   5. The two-mode squeezed vacuum $|\Psi_q\rangle=\sqrt{1-q^2}\sum_n q^n|n,n\rangle$ and products $\bigotimes_j|\Psi_{q_j}\rangle$; tensor products $\sigma_1\otimes\cdots\otimes\sigma_m$ of two-mode states with the cut $A_1\cdots A_m:B_1\cdots B_m$, and $\rho^{\otimes m}$; two-mode marginals; the exchange of parties.
--   6. $\liminf_m$ and $\limsup_m$ of $E_F(\rho^{\otimes m})/m$, the entanglement cost $E_C(\rho)=\lim_mE_F(\rho^{\otimes m})/m$ without assuming the limit exists.
--   7. $G_t(C)=\|ta^\dagger C-Ca^\dagger\|_2^2$ for a coefficient operator $C$ (Eq. (S4)).
--
--   **Formalization Note** Unbounded operators act on all coefficient functions by their matrix elements. Expectations of nonnegative operators are taken in $[0,\infty]$.
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, pp. 1-3, Eqs. (3), (5); Sec. S1, Eq. (S4), p. 7

import Mathlib
import Definitions.hex_1f.hex_10.Def_AdessoEoF_Matrices

open scoped ENNReal ComplexConjugate

namespace AdessoEoF

/-!
# Bosonic modes in the Fock basis

G. Adesso, *Optimality of Gaussian Entanglement of Formation*, arXiv:2608.01909v3,
pp. 1–3 (Eqs. (3), (5), (8), (9), (19)), Sec. S1 (p. 7), Sec. S6 (p. 12), Sec. S7 (p. 15).

A system of bosonic modes labelled by a finite type `M` has the Fock basis `|x⟩`,
`x : M → ℕ` (occupation numbers). A bipartite system with Alice's modes `MA` and Bob's modes `MB`
has index set `BiIdx MA MB = (MA → ℕ) × (MB → ℕ)` (the cut `A = A₁⋯ : B = B₁⋯`). The two-mode
system of the Letter is `TwoModeIdx = BiIdx Unit Unit` (one mode on each side; `Unit → ℕ ≃ ℕ`).

Operators are given by their action on coefficient functions `f : ι → ℂ`
(`f = ∑ₓ f(x)|x⟩`):
* `(a_j f)(x) = √(x_j + 1) f(x + e_j)` and `(a_j† f)(x) = √(x_j) f(x − e_j)` (`0` if `x_j = 0`),
  i.e. `a|n⟩ = √n |n−1⟩`, `a†|n⟩ = √(n+1)|n+1⟩`; `aA`, `aAdag` act on Alice's modes, `bB`, `bBdag`
  on Bob's.
* quadratures `x = (a + a†)/√2`, `p = (a − a†)/(i√2)` (so `a = (x + ip)/√2`, `[x, p] = i`,
  vacuum covariance `I/2`, p. 1–2).

Energies and the EPR observable:
* `energyVec ψ = ∑ₓ |x| |ψ(x)|²` (total photon number) and `energyMat ρ = ∑ₓ |x| ρ_{xx}`; a state
  has *finite mean energy* when this is finite.
* `eprOp o t j k`: `t a_j − b_k†` (orientation `o = false`) or `t b_k − a_j†` (`o = true`, the roles
  of `a` and `b` exchanged). `D̂_t = (ta − b†)†(ta − b†)` (Eq. (3)).
* `eprExp o t j k ψ = ‖(t a_j − b_k†)ψ‖² = ⟨ψ|D̂_t|ψ⟩` (resp. with `a`, `b` exchanged), and
  `eprTrace o t j k ρ = Tr(ρ D̂_t) = ∑_z (O ρ O†)_{zz}` for a density matrix, both in `ℝ≥0∞`.

Moments and covariance matrices (p. 2):
* `traceOp X ρ = Tr(X ρ) = ∑_z (X ρ)_{zz}`.
* For a family of quadratures `R : κ → op`, `firstMom R ρ r = Tr(ρ R_r)` and
  `covOf R ρ r s = Tr(ρ {R_r − d_r, R_s − d_s})/2` (real parts).
* `Rpair j k` is `(x_{A_j}, p_{A_j}, x_{B_k}, p_{B_k})` indexed by `Fin 2 ⊕ Fin 2`
  (`inl` = Alice's mode, `inr` = Bob's mode, `0` = `x`, `1` = `p`); `RM` is the vector of all
  quadratures of a bipartite system indexed by `(MA × Fin 2) ⊕ (MB × Fin 2)`; `R1` is the vector of
  quadratures of a single (unpartitioned) system indexed by `M × Fin 2`.

States built from pairs of modes:
* `tmsv q` is the two-mode squeezed vacuum `|Ψ_q⟩ = √(1−q²) ∑ₙ qⁿ |n, n⟩` (Eq. (5)), and
  `prodTmsv q = ⊗ⱼ |Ψ_{q_j}⟩_{A_j B_j}` on `m` pairs.
* `tensorPairs σ` is `σ₁ ⊗ ⋯ ⊗ σₘ` for two-mode states `σⱼ`, as a state of the `m` pairs
  `(A_j, B_j)` with the cut `A₁⋯Aₘ : B₁⋯Bₘ`; `tensorPow ρ m = ρ^{⊗m}`.
* `pairMarginal ρ i k` is the two-mode marginal of `ρ` on Alice's mode `i` and Bob's mode `k`
  (partial trace over all other modes).
* `ECinf ρ = liminf_m E_F(ρ^{⊗m})/m` and `ECsup ρ = limsup_m E_F(ρ^{⊗m})/m`: the entanglement cost
  `E_C(ρ) = lim_m E_F(ρ^{⊗m})/m` (p. 3) without assuming that the limit exists.
* `swapState ρ` exchanges the roles of the two parties.
* `Gt t C = ‖t a†C − C a†‖₂²` (Eq. (S4)) for a coefficient operator `C` of a two-mode pure state
  `|ψ_C⟩ = ∑ C_{mn} |m, n⟩` (Eq. (S1)).

**Formalization Note.** The ladder operators are unbounded; they act on all coefficient functions
by their matrix elements (each output coefficient is a finite combination of input coefficients).
On finite-energy vectors their outputs are square summable. `eprExp` and `eprTrace` are sums of
nonnegative terms in `ℝ≥0∞`; for a density matrix `(OρO†)_{zz} ≥ 0`, and for `ρ = |ψ⟩⟨ψ|`,
`eprTrace` reduces to `eprExp`. The moment sums converge absolutely for states of finite mean
energy, which is where they are used.
-/

/-- Occupation numbers of the modes `M`. -/
abbrev Occ (M : Type*) := M → ℕ

/-- Fock index of a bipartite system: Alice's occupations and Bob's occupations. -/
abbrev BiIdx (MA MB : Type*) := Occ MA × Occ MB

/-- Fock index of the two-mode system (one mode `A`, one mode `B`). -/
abbrev TwoModeIdx := BiIdx Unit Unit

/-- An operator acting on coefficient functions. -/
abbrev CoeffOp (ι : Type*) := (ι → ℂ) → (ι → ℂ)

section single

variable {M : Type*} [DecidableEq M]

/-- Annihilation operator `a_j` of a mode of a single system: `(a_j f)(x) = √(x_j+1) f(x + e_j)`. -/
noncomputable def lowerM (j : M) : CoeffOp (Occ M) :=
  fun f x => (Real.sqrt ((x j : ℝ) + 1) : ℂ) * f (Function.update x j (x j + 1))

/-- Creation operator `a_j†` of a mode of a single system: `(a_j† f)(x) = √(x_j) f(x − e_j)`
(`0` if `x_j = 0`). -/
noncomputable def raiseM (j : M) : CoeffOp (Occ M) :=
  fun f x => if x j = 0 then 0 else (Real.sqrt (x j : ℝ) : ℂ) * f (Function.update x j (x j - 1))

/-- The quadratures `x_j = (a_j + a_j†)/√2` (`r = 0`) and `p_j = (a_j − a_j†)/(i√2)` (`r = 1`)
of a single system, indexed by `M × Fin 2`. -/
noncomputable def R1 : M × Fin 2 → CoeffOp (Occ M) :=
  fun jr f x =>
    if jr.2 = 0 then (lowerM jr.1 f x + raiseM jr.1 f x) / (Real.sqrt 2 : ℂ)
    else (lowerM jr.1 f x - raiseM jr.1 f x) / (Complex.I * (Real.sqrt 2 : ℂ))

end single

section bipartite

variable {MA MB : Type*} [DecidableEq MA] [DecidableEq MB]

/-- `a_j` on Alice's mode `j`. -/
noncomputable def aA (j : MA) : CoeffOp (BiIdx MA MB) :=
  fun f x => lowerM j (fun y => f (y, x.2)) x.1

/-- `a_j†` on Alice's mode `j`. -/
noncomputable def aAdag (j : MA) : CoeffOp (BiIdx MA MB) :=
  fun f x => raiseM j (fun y => f (y, x.2)) x.1

/-- `b_k` on Bob's mode `k`. -/
noncomputable def bB (k : MB) : CoeffOp (BiIdx MA MB) :=
  fun f x => lowerM k (fun y => f (x.1, y)) x.2

/-- `b_k†` on Bob's mode `k`. -/
noncomputable def bBdag (k : MB) : CoeffOp (BiIdx MA MB) :=
  fun f x => raiseM k (fun y => f (x.1, y)) x.2

/-- Quadratures of a pair (Alice's mode `j`, Bob's mode `k`) in the order
`(x_A, p_A, x_B, p_B)`, indexed by `Fin 2 ⊕ Fin 2`. -/
noncomputable def Rpair (j : MA) (k : MB) : Fin 2 ⊕ Fin 2 → CoeffOp (BiIdx MA MB)
  | Sum.inl 0 => fun f x => (aA j f x + aAdag j f x) / (Real.sqrt 2 : ℂ)
  | Sum.inl 1 => fun f x => (aA j f x - aAdag j f x) / (Complex.I * (Real.sqrt 2 : ℂ))
  | Sum.inr 0 => fun f x => (bB k f x + bBdag k f x) / (Real.sqrt 2 : ℂ)
  | Sum.inr 1 => fun f x => (bB k f x - bBdag k f x) / (Complex.I * (Real.sqrt 2 : ℂ))

/-- All quadratures of a bipartite system, indexed by `(MA × Fin 2) ⊕ (MB × Fin 2)`
(Alice's modes first; `0` = `x`, `1` = `p`). -/
noncomputable def RM : (MA × Fin 2) ⊕ (MB × Fin 2) → CoeffOp (BiIdx MA MB)
  | Sum.inl (j, r) => fun f x => if r = 0 then (aA j f x + aAdag j f x) / (Real.sqrt 2 : ℂ)
        else (aA j f x - aAdag j f x) / (Complex.I * (Real.sqrt 2 : ℂ))
  | Sum.inr (k, r) => fun f x => if r = 0 then (bB k f x + bBdag k f x) / (Real.sqrt 2 : ℂ)
        else (bB k f x - bBdag k f x) / (Complex.I * (Real.sqrt 2 : ℂ))

/-- The generalized EPR operator `t a_j − b_k†` (`o = false`), or `t b_k − a_j†` (`o = true`,
roles of `a` and `b` exchanged); `D̂_t = O†O` (Eq. (3)). -/
noncomputable def eprOp (o : Bool) (t : ℝ) (j : MA) (k : MB) : CoeffOp (BiIdx MA MB) :=
  fun f x => if o then (t : ℂ) * bB k f x - aAdag j f x else (t : ℂ) * aA j f x - bBdag k f x

/-- `⟨ψ|D̂_t|ψ⟩ = ‖(t a_j − b_k†)ψ‖²` (resp. with `a`, `b` exchanged), in `ℝ≥0∞` (Eq. (3)). -/
noncomputable def eprExp (o : Bool) (t : ℝ) (j : MA) (k : MB) (ψ : BiIdx MA MB → ℂ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (‖eprOp o t j k ψ x‖ ^ 2)

/-- Total photon number of Alice's and Bob's modes at the Fock index `x`. -/
def totalN [Fintype MA] [Fintype MB] (x : BiIdx MA MB) : ℕ := (∑ j, x.1 j) + ∑ k, x.2 k

/-- Mean energy (expected total photon number) of a vector, in `ℝ≥0∞`. -/
noncomputable def energyVec [Fintype MA] [Fintype MB] (ψ : BiIdx MA MB → ℂ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal ((totalN x : ℝ) * ‖ψ x‖ ^ 2)

/-- Mean energy `Tr(ρ N)` of a density matrix, in `ℝ≥0∞`. -/
noncomputable def energyMat [Fintype MA] [Fintype MB] (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) :
    ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal ((totalN x : ℝ) * (ρ x x).re)

/-- Tensor product of two-mode states `σ₁ ⊗ ⋯ ⊗ σₘ`, a state of the `m` pairs `(A_j, B_j)` with
the cut `A₁⋯Aₘ : B₁⋯Bₘ`. -/
def tensorPairs {m : ℕ} (σ : Fin m → TwoModeIdx → TwoModeIdx → ℂ) :
    BiIdx (Fin m) (Fin m) → BiIdx (Fin m) (Fin m) → ℂ :=
  fun x y => ∏ j, σ j (fun _ => x.1 j, fun _ => x.2 j) (fun _ => y.1 j, fun _ => y.2 j)

/-- `ρ^{⊗m}` for a two-mode state `ρ`, with the cut `A₁⋯Aₘ : B₁⋯Bₘ`. -/
def tensorPow (ρ : TwoModeIdx → TwoModeIdx → ℂ) (m : ℕ) :
    BiIdx (Fin m) (Fin m) → BiIdx (Fin m) (Fin m) → ℂ :=
  tensorPairs (fun _ : Fin m => ρ)

/-- The two-mode marginal of `ρ` on Alice's mode `i` and Bob's mode `k` (partial trace over all
other modes). -/
noncomputable def pairMarginal (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) (i : MA) (k : MB) :
    TwoModeIdx → TwoModeIdx → ℂ :=
  fun p p' => ∑' z : {z : BiIdx MA MB // z.1 i = 0 ∧ z.2 k = 0},
    ρ (Function.update z.1.1 i (p.1 ()), Function.update z.1.2 k (p.2 ()))
      (Function.update z.1.1 i (p'.1 ()), Function.update z.1.2 k (p'.2 ()))

/-- The same state with the roles of the two parties exchanged. -/
def swapState (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) : BiIdx MB MA → BiIdx MB MA → ℂ :=
  fun x y => ρ x.swap y.swap

end bipartite

section general

variable {ι κ : Type*}

/-- `Tr(X ρ) = ∑_z (X ρ)_{zz}` for an operator `X` acting on coefficient functions. -/
noncomputable def traceOp (X : CoeffOp ι) (ρ : ι → ι → ℂ) : ℂ :=
  ∑' z, X (fun y => ρ y z) z

/-- `Tr(ρ O†O) = ∑_z (O ρ O†)_{zz}`, in `ℝ≥0∞`. -/
noncomputable def traceSandwich (O : CoeffOp ι) (ρ : ι → ι → ℂ) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (O (fun y => conj (O (fun x => conj (ρ y x)) z)) z).re

/-- First moments `d_r = Tr(ρ R_r)` of a family of quadratures. -/
noncomputable def firstMom (R : κ → CoeffOp ι) (ρ : ι → ι → ℂ) (r : κ) : ℝ :=
  (traceOp (R r) ρ).re

/-- Covariance matrix `V_{rs} = Tr(ρ {R_r − d_r, R_s − d_s})/2` (p. 2). -/
noncomputable def covOf (R : κ → CoeffOp ι) (ρ : ι → ι → ℂ) : Matrix κ κ ℝ :=
  fun r s => ((traceOp (R r ∘ R s) ρ).re + (traceOp (R s ∘ R r) ρ).re) / 2 -
    firstMom R ρ r * firstMom R ρ s

end general

/-- `Tr(ρ D̂_t)` for the pair (Alice's mode `j`, Bob's mode `k`) with orientation `o` (Eq. (9)). -/
noncomputable def eprTrace {MA MB : Type*} [DecidableEq MA] [DecidableEq MB] (o : Bool) (t : ℝ)
    (j : MA) (k : MB) (ρ : BiIdx MA MB → BiIdx MA MB → ℂ) : ℝ≥0∞ :=
  traceSandwich (eprOp o t j k) ρ

/-- The two-mode squeezed vacuum `|Ψ_q⟩ = √(1−q²) ∑ₙ qⁿ |n, n⟩` (Eq. (5)). -/
noncomputable def tmsv (q : ℝ) : TwoModeIdx → ℂ :=
  fun x => if x.1 () = x.2 () then ((Real.sqrt (1 - q ^ 2) * q ^ (x.1 ())  : ℝ) : ℂ) else 0

/-- `⊗ⱼ |Ψ_{q_j}⟩_{A_j B_j}` on `m` pairs of modes. -/
noncomputable def prodTmsv {m : ℕ} (q : Fin m → ℝ) : BiIdx (Fin m) (Fin m) → ℂ :=
  fun x => ∏ j, tmsv (q j) (fun _ => x.1 j, fun _ => x.2 j)

/-- `liminf_m E_F(ρ^{⊗m})/m` (lower entanglement cost of a two-mode state). -/
noncomputable def ECinf (ρ : TwoModeIdx → TwoModeIdx → ℂ) : ℝ≥0∞ :=
  Filter.liminf (fun m : ℕ => EF (tensorPow ρ m) / m) Filter.atTop

/-- `limsup_m E_F(ρ^{⊗m})/m` (upper entanglement cost of a two-mode state). -/
noncomputable def ECsup (ρ : TwoModeIdx → TwoModeIdx → ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun m : ℕ => EF (tensorPow ρ m) / m) Filter.atTop


/-- `G_t(C) = ‖t a†C − C a†‖₂²` for a coefficient operator `C : ℓ²(ℕ) → ℓ²(ℕ)` (Eq. (S4)), with the
Fock matrix of `a†`: `(a†C)_{mn} = √m C_{m−1,n}`, `(C a†)_{mn} = √(n+1) C_{m,n+1}`; in `ℝ≥0∞`. -/
noncomputable def Gt (t : ℝ) (C : ℕ → ℕ → ℂ) : ℝ≥0∞ :=
  ∑' p : ℕ × ℕ, ENNReal.ofReal (‖(t : ℂ) * (if p.1 = 0 then 0 else
      (Real.sqrt (p.1 : ℝ) : ℂ) * C (p.1 - 1) p.2) -
    (Real.sqrt ((p.2 : ℝ) + 1) : ℂ) * C p.1 (p.2 + 1)‖ ^ 2)

end AdessoEoF


