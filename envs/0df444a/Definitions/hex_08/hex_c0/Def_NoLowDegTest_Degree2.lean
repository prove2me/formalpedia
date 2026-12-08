-- Prove2me | Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2
-- name    : NoLowDegTest_Degree2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:09.309076+00:00
-- url     : https://prove2.me/theorems/08c043fd-215c-5a31-a003-e9c0310a221f
-- title:
--   The degree-2 ensembles $\rho_0$, $\rho_1$ and the rank projections $\Pi_{=t}$, $\Pi_{<t}$
-- statement:
--   For $X=(x_1,\dots,x_t)$, $x_j\in\mathbb F_q^m$, write $X\in\mathbb F_q^{m\times t}$ for the matrix with columns $x_j$ and $|X\rangle=|x_1,\dots,x_t\rangle$.
--
--   - $f_{Q,\ell}(x)=x^\top Qx+\langle\ell,x\rangle$ for $Q\in\mathbb F_q^{m\times m}$, $\ell\in\mathbb F_q^m$; $|\psi_f\rangle=q^{-m/2}\sum_x\omega^{f(x)}|x\rangle$.
--   - $\rho_0=\mathbb E_{Q,\ell}|\psi_{f_{Q,\ell}}\rangle\langle\psi_{f_{Q,\ell}}|^{\otimes t}$ with $Q$, $\ell$ uniform.
--   - $H_v=\{x:\langle x,v\rangle=0\}$; $|\psi_{v,f}\rangle=q^{-(m-1)/2}\sum_{x\in H_v}\omega^{f(x)}|x\rangle$; $\rho_1=\mathbb E_{v\ne0,Q,\ell}|\psi_{v,f_{Q,\ell}}\rangle\langle\psi_{v,f_{Q,\ell}}|^{\otimes t}$, $v$ uniform on $\mathbb F_q^m\setminus\{0\}$.
--   - $P_v^{\otimes t}$: the diagonal projection onto the $X$ whose columns all lie in $H_v$.
--   - $\Pi_{=t}=\sum_{\mathrm{rk}X=t}|X\rangle\langle X|$, $\Pi_{<t}=I-\Pi_{=t}$.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Section 3.4, pp. 18-19

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix

/-!
The degree-2 ensembles of Alrabiah, Arunachalam, Grewal and Wright, *No low-degree tests for quantum
states* (arXiv:2608.00265v1), Section 3.4 (pp. 18-20).

`t` copies of `ℂ^{F_q^m}` are indexed by `X = (x_1, …, x_t) : Fin t → (Fin m → ZMod q)`, i.e. by
the matrix `X ∈ F_q^{m×t}` whose `j`-th column is `x_j` (`colMat X`), `|X⟩ = |x_1, …, x_t⟩`.
-/

namespace NoLowDegTest

/-- The quadratic polynomial `f_{Q,ℓ}(x) = xᵀQx + ⟨ℓ, x⟩` (p. 18). -/
def quadPoly {m q : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod q)) (ℓ : Fin m → ZMod q) :
    (Fin m → ZMod q) → ZMod q :=
  fun x => x ⬝ᵥ (Q *ᵥ x) + ℓ ⬝ᵥ x

/-- The matrix `X ∈ F_q^{m×t}` whose `j`-th column is `x_j` (p. 18). -/
def colMat {m q t : ℕ} (X : Fin t → (Fin m → ZMod q)) : Matrix (Fin m) (Fin t) (ZMod q) :=
  Matrix.of fun r j => X j r

/-- `ρ0 = E_{Q,ℓ} |ψ_{f_{Q,ℓ}}⟩⟨ψ_{f_{Q,ℓ}}|^{⊗t}` for uniformly random `Q ∈ F_q^{m×m}`,
`ℓ ∈ F_q^m` (p. 18), where `|ψ_f⟩ = q^{−m/2} ∑_x ω^{f(x)} |x⟩` is `phaseState f`. -/
noncomputable def rho0 (m q t : ℕ) [NeZero q] :
    Matrix (Fin t → (Fin m → ZMod q)) (Fin t → (Fin m → ZMod q)) ℂ :=
  (((q : ℂ) ^ (m * m + m))⁻¹) •
    ∑ Q : Matrix (Fin m) (Fin m) (ZMod q), ∑ ℓ : Fin m → ZMod q,
      proj (tensorPow (phaseState (quadPoly Q ℓ)) t)

/-- The hyperplane `H_v = {x ∈ F_q^m : ⟨x, v⟩ = 0}` (p. 19). -/
def hyperplane {m q : ℕ} (v : Fin m → ZMod q) : Set (Fin m → ZMod q) :=
  {x | x ⬝ᵥ v = 0}

/-- `|ψ_{v,f}⟩ = q^{−(m−1)/2} ∑_{x ∈ H_v} ω^{f(x)} |x⟩` (p. 19). -/
noncomputable def hyperState {m q : ℕ} (v : Fin m → ZMod q) (f : (Fin m → ZMod q) → ZMod q) :
    (Fin m → ZMod q) → ℂ :=
  fun x => if x ⬝ᵥ v = 0 then (((q : ℝ) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) * omegaPow q (f x) else 0

/-- `ρ1 = E_{v ≠ 0^m, f} |ψ_{v,f}⟩⟨ψ_{v,f}|^{⊗t}` (p. 19): `v` uniform on `F_q^m ∖ {0}` and
`f = f_{Q,ℓ}` with the same uniform `(Q, ℓ)` as `ρ0`. -/
noncomputable def rho1 (m q t : ℕ) [NeZero q] :
    Matrix (Fin t → (Fin m → ZMod q)) (Fin t → (Fin m → ZMod q)) ℂ :=
  ((((q : ℂ) ^ m - 1) * (q : ℂ) ^ (m * m + m))⁻¹) •
    ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
      ∑ Q : Matrix (Fin m) (Fin m) (ZMod q), ∑ ℓ : Fin m → ZMod q,
        proj (tensorPow (hyperState v (quadPoly Q ℓ)) t)

/-- `P_v^{⊗t}`, `P_v = ∑_{x ∈ H_v} |x⟩⟨x|` (p. 19): the diagonal projection onto the `X` all of
whose columns lie in `H_v`. -/
def Pvt {m q : ℕ} (v : Fin m → ZMod q) (t : ℕ) :
    Matrix (Fin t → (Fin m → ZMod q)) (Fin t → (Fin m → ZMod q)) ℂ :=
  diagonal fun X => if ∀ j, X j ⬝ᵥ v = 0 then 1 else 0

/-- `Π_{=t} = ∑_{X : rk(X) = t} |X⟩⟨X|` (p. 19). -/
noncomputable def PiEq (m q t : ℕ) :
    Matrix (Fin t → (Fin m → ZMod q)) (Fin t → (Fin m → ZMod q)) ℂ :=
  diagonal fun X => if (colMat X).rank = t then 1 else 0

/-- `Π_{<t} = I − Π_{=t}` (p. 19). -/
noncomputable def PiLt (m q t : ℕ) :
    Matrix (Fin t → (Fin m → ZMod q)) (Fin t → (Fin m → ZMod q)) ℂ :=
  1 - PiEq m q t

end NoLowDegTest


