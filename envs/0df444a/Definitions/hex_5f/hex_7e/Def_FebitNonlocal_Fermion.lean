-- Prove2me | Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion
-- name    : FebitNonlocal_Fermion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:07:56.038212+00:00
-- url     : https://prove2.me/theorems/5f7ebac2-aabf-5ff0-a516-5a2a5fa4cef2
-- title:
--   Fermionic Fock space (CAR, Jordan–Wigner), the state (B.4)/(E.1), the even local PVMs (B.6) and the fermionic distribution $P^l_f$
-- statement:
--   For $M$ fermionic modes the Fock space has the basis $|n_1\dots n_M)$, $n_k\in\{0,1\}$ (A.13); the annihilation operators $f_k$ (Jordan–Wigner, mode order $0<1<\dots$) satisfy the CAR (A.12); $f_k^\dagger$, $n_k=f_k^\dagger f_k$, vacuum $|\Omega)$.
--
--   For $N$ parties there are $2N$ modes $\theta_R$, $\theta_L$. The state (B.4), (E.1)-(E.2) is
--   $$|\psi)=2^{-N/2}(f^\dagger_{0L}+f^\dagger_{0R})(f^\dagger_{1L}+f^\dagger_{1R})\cdots(f^\dagger_{N-1,L}+f^\dagger_{N-1,R})|\Omega)=|\psi^+_0)\wedge\cdots\wedge|\psi^+_{N-1}).$$
--   In wiring $\sigma$ party $i$ holds its own mode $i_L:=\theta_R$ ($\theta=i$) and the received mode $i_R:=(\sigma i)_L$ and measures (B.6): $\Pi^0=(1-n_{iR})(1-n_{iL})$, $\Pi^2=n_{iR}n_{iL}$, $\Pi^{1_\pm}_{i,x}=c_\pm(1-n_{iR})(1-n_{iL})c_\pm^\dagger$ with $c_\pm=u^\pm_{i,x}f^\dagger_{iL}+v^\pm_{i,x}f^\dagger_{iR}$ (the projection onto $c_\pm|\Omega)$ on the two local modes). The fermionic distribution is
--   $$P^\sigma_f(a\mid x)=(\psi|\,\Pi^{a_0}_{0,x_0}\cdots\Pi^{a_{N-1}}_{N-1,x_{N-1}}\,|\psi).$$
--
--   **Formalization Note** The local projectors are even, so $P_f$ does not depend on the Jordan–Wigner mode order; with (B.17)/(B.18) it reproduces (B.9)-(B.12) (numerical check recorded in the mission notes).
-- source:
--   arXiv:2606.12363v1, Sections A.2, B and E, pp. 15-19, 26-29, Eqs. (A.12)-(A.13), (B.4), (B.6), (E.1)-(E.2)

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game

open scoped ComplexConjugate Matrix

namespace FebitNonlocal

/-! ## Fermionic Fock space of `M` modes (CAR) -/

/-- Occupation configurations of `M` fermionic modes; `t k = true` means mode `k` is occupied.
The Fock states `|n₁ … n_M)` (A.13) form the basis of the Fock space `ℂ^{Conf M}`. -/
abbrev Conf (M : ℕ) := Fin M → Bool

/-- Jordan–Wigner sign `(−1)^{#\{j < k : t j\}}`. -/
def jwSign {M : ℕ} (t : Conf M) (k : Fin M) : ℂ :=
  (-1) ^ (Finset.univ.filter fun j => j < k ∧ t j = true).card

/-- Annihilation operator `f_k` in the Jordan–Wigner representation (mode order `0 < 1 < ⋯`);
the `f_k` satisfy the CAR (A.12) `{f_j, f_k} = 0`, `{f_j, f_k†} = δ_{jk}`. -/
def ann {M : ℕ} (k : Fin M) : Matrix (Conf M) (Conf M) ℂ :=
  fun s t => if t k = true ∧ s = Function.update t k false then jwSign t k else 0

/-- Creation operator `f_k† = (f_k)†`. -/
def cre {M : ℕ} (k : Fin M) : Matrix (Conf M) (Conf M) ℂ := (ann k)ᴴ

/-- Number operator `n_k = f_k† f_k`. -/
def numOp {M : ℕ} (k : Fin M) : Matrix (Conf M) (Conf M) ℂ := cre k * ann k

/-- The vacuum `|Ω)`. -/
def vacuum {M : ℕ} : Conf M → ℂ := fun s => if s = fun _ => false then 1 else 0

/-- Mode `θ_R` (kept half of source `θ`) among the `2N` modes. -/
def modeR {N : ℕ} (θ : Fin N) : Fin (2 * N) := ⟨2 * θ.val, by omega⟩

/-- Mode `θ_L` (sent half of source `θ`) among the `2N` modes. -/
def modeL {N : ℕ} (θ : Fin N) : Fin (2 * N) := ⟨2 * θ.val + 1, by omega⟩

/-- The fermionic initial state (B.4), (E.1)-(E.2):
`|ψ) = 2^{-N/2} (f†_{0L} + f†_{0R})(f†_{1L} + f†_{1R}) ⋯ (f†_{(N-1)L} + f†_{(N-1)R}) |Ω)`,
the wedge product `|ψ⁺_0) ∧ ⋯ ∧ |ψ⁺_{N-1})` of one single-fermion state per party. -/
noncomputable def fermiState (N : ℕ) : Conf (2 * N) → ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) ^ N •
    ((List.ofFn fun θ : Fin N => cre (modeL θ) + cre (modeR θ)).prod *ᵥ vacuum)

/-- The even local PVM (B.6) of party `i` in wiring `σ` on input `x`: party `i` holds its own mode
`i_L := θ_R` (`θ = i`) and the received mode `i_R := (σ i)_L`;
`Π⁰ = (1 − n_{iR})(1 − n_{iL})`, `Π² = n_{iR} n_{iL}`,
`Π^{1±}_{i,x} = c_± (1 − n_{iR})(1 − n_{iL}) c_±†` with `c_± = u^±_{i,x} f†_{iL} + v^±_{i,x} f†_{iR}`
(the projection onto `c_±|Ω)` on the two local modes). -/
noncomputable def fermiProj {N : ℕ} (c : Coeffs N) (σ : Equiv.Perm (Fin N)) (i : Fin N)
    (x : Fin 2) : Outcome → Matrix (Conf (2 * N)) (Conf (2 * N)) ℂ :=
  let r := modeL (σ i)
  let l := modeR i
  let P0 := (1 - numOp r) * (1 - numOp l)
  let cd : Bool → Matrix (Conf (2 * N)) (Conf (2 * N)) ℂ :=
    fun s => c.u i x s • cre l + c.v i x s • cre r
  fun a => match a with
    | .zero => P0
    | .two => numOp r * numOp l
    | .onePlus => cd true * P0 * (cd true)ᴴ
    | .oneMinus => cd false * P0 * (cd false)ᴴ

/-- The fermionic distribution `P^σ_f(a | x) = (ψ| Π^{a₀}_{0,x₀} ⋯ Π^{a_{N-1}}_{N-1,x_{N-1}} |ψ)`
of the rewiring experiment in wiring `σ` (Supplemental Material E). -/
noncomputable def fermiProb {N : ℕ} (c : Coeffs N) (σ : Equiv.Perm (Fin N)) (a : Fin N → Outcome)
    (x : Fin N → Fin 2) : ℝ :=
  (star (fermiState N) ⬝ᵥ
    ((List.ofFn fun i => fermiProj c σ i (x i) (a i)).prod *ᵥ fermiState N)).re

end FebitNonlocal


