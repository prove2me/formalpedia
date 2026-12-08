-- Prove2me | Definitions.hex_23.hex_4c.Def_RegChannelRenyi_Applications
-- name    : RegChannelRenyi_Applications
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:19.882863+00:00
-- url     : https://prove2.me/theorems/234cd273-11c0-5f47-b7c8-9ea792a2621c
-- title:
--   Generalized diamond norm (146), subchannel smoothing (145), output smoothing (148), sequential compositions (REAT), and the generalized-Stein quantities (156)
-- statement:
--   - $\|E-E'\|_{\diamond,+}=\frac12\sup_{\psi_{RA}}\{\|E_R(\psi)-E'_R(\psi)\|_1+|\operatorname{tr}[E_R(\psi)-E'_R(\psi)]|\}$ (146), over every finite reference $R$ and unit vector $\psi$;
--   - $D^{\varepsilon,\le}_{\max}(E\|F)=\inf\{D_{\max}(E'\|F):E'\in\mathrm{CPTN},\ \|E-E'\|_{\diamond,+}\le\varepsilon\}$ (145);
--   - $D^{\varepsilon,\mathrm{out}}_{\max}(E\|F)=\sup_{\psi_{RA}}D^\varepsilon_{\max}(E_R(\psi)\|F_R(\psi))$ (148);
--   - for maps $A_i:L(R_iS_i)\to L(R_{i+1}S_{i+1})$ ($i\ge0$), the composition $A_{n-1}\circ\dots\circ A_0$ (the paper's $A_n\circ\dots\circ A_1$);
--   - for $\sigma$ on $H^{\otimes n}$ and $\sigma'$ on $H^{\otimes m}$, $\sigma\otimes\sigma'$ on $H^{\otimes(n+m)}$; $D(\rho\|\mathcal S)=\inf_{\sigma\in\mathcal S}D(\rho\|\sigma)$; $\beta^\varepsilon_n(\rho\|\mathcal S)=\inf_{0\le T\le1}\{\sup_{\sigma\in\mathcal S}\operatorname{tr}[\sigma T]:\operatorname{tr}[\rho T]\ge1-\varepsilon\}$ (156), valued in $[0,\infty]$.
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Equations (145)-(146), (148), p. 16; Equation (156), p. 17

import Mathlib
import Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

open Classical

/-!
Quantities of Sections 4.3-4.5 (Schmitt–Sutter, arXiv:2609.29885v1, pp. 16-17).

* `genDiamond E E'` is the generalized diamond norm (146) of [20]:
  `‖E − E'‖_{⋄,+} = ½ sup_{ψ_RA} {‖E_R(ψ) − E'_R(ψ)‖₁ + |tr[E_R(ψ) − E'_R(ψ)]|}`, over every finite
  reference `R = ℂ^{k+1}` and unit vector `ψ`.
* `dmaxCPTN ε E F = inf{D_max(E'‖F) : E' ∈ CPTN, ‖E − E'‖_{⋄,+} ≤ ε}` (145).
* `dmaxOut ε E F = sup_{ψ_RA} D^ε_max(E_R(ψ)‖F_R(ψ))` (148).
* `chainComp A n = A_{n−1} ∘ ⋯ ∘ A_0` for a sequence of maps between the systems
  `R_i ⊗ S_i` of the REAT (the paper's `A_n ∘ ⋯ ∘ A_1`, indexed from `0`).
* `kronCat σ σ'` is `σ ⊗ σ'` on `H^{⊗n} ⊗ H^{⊗m} ≅ H^{⊗(n+m)}` (concatenation of tensor factors);
  `setRelEnt ρ S = inf_{σ ∈ S} D(ρ‖σ)` and `steinBeta ε ρ S` is the type-II error (156).
-/

namespace RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Generalized diamond norm `‖E − E'‖_{⋄,+}`, Equation (146), in `EReal`. -/
def genDiamond (E E' : MatrixMap a b ℂ) : EReal :=
  (((1 : ℝ) / 2 : ℝ) : EReal) *
    ⨆ (k : ℕ) (ψ : Fin (k + 1) × a → ℂ) (_ : IsUnitVec ψ),
      (((traceNorm (idTensor (Fin (k + 1)) E (pureState ψ) -
            idTensor (Fin (k + 1)) E' (pureState ψ)) +
          ‖(idTensor (Fin (k + 1)) E (pureState ψ) -
            idTensor (Fin (k + 1)) E' (pureState ψ)).trace‖ : ℝ)) : EReal)

/-- Subchannel-smoothed max-divergence `D^{ε,≤}_max(E‖F)`, Equation (145): the infimum of
`D_max(E'‖F)` over completely positive trace-non-increasing `E'` with `‖E − E'‖_{⋄,+} ≤ ε`. -/
def dmaxCPTN (ε : ℝ) (E F : MatrixMap a b ℂ) : EReal :=
  ⨅ (E' : MatrixMap a b ℂ) (_ : IsCPTN E' ∧ genDiamond E E' ≤ (ε : EReal)), channelDmax E' F

/-- Output-smoothed channel max-divergence `D^{ε,out}_max(E‖F)`, Equation (148). -/
def dmaxOut (ε : ℝ) (E F : MatrixMap a b ℂ) : EReal :=
  ⨆ (k : ℕ) (ψ : Fin (k + 1) × a → ℂ) (_ : IsUnitVec ψ),
    smoothDmax ε (idTensor (Fin (k + 1)) E (pureState ψ)) (idTensor (Fin (k + 1)) F (pureState ψ))

/-- The composition `A_{n−1} ∘ ⋯ ∘ A_0 : L(R_0 ⊗ S_0) → L(R_n ⊗ S_n)` of a sequence of maps
`A_i : L(R_i ⊗ S_i) → L(R_{i+1} ⊗ S_{i+1})` (`chainComp A 0` is the identity). -/
def chainComp {R S : ℕ → Type} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (A : ∀ i, MatrixMap (R i × S i) (R (i + 1) × S (i + 1)) ℂ) :
    (n : ℕ) → MatrixMap (R 0 × S 0) (R n × S n) ℂ
  | 0 => LinearMap.id
  | n + 1 => (A n).comp (chainComp A n)

/-- `σ ⊗ σ'` for `σ` on `H^{⊗n}` and `σ'` on `H^{⊗m}`, as an operator on `H^{⊗(n+m)}`
(the first `n` tensor factors carry `σ`). -/
def kronCat {ι : Type} {n m : ℕ} (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ)
    (σ' : Matrix (Fin m → ι) (Fin m → ι) ℂ) : Matrix (Fin (n + m) → ι) (Fin (n + m) → ι) ℂ :=
  Matrix.of fun x y =>
    σ (fun i => x (Fin.castAdd m i)) (fun i => y (Fin.castAdd m i)) *
      σ' (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd n j))

/-- `D(ρ‖S) = inf_{σ ∈ S} D(ρ‖σ)` (the paper's `min`; attainment is not asserted). -/
def setRelEnt {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ)
    (S : Set (Matrix d d ℂ)) : EReal :=
  ⨅ σ ∈ S, relEnt ρ σ

/-- Worst-case type-II error `sup_{σ ∈ S} tr[σ T]` of a test `T`, in `[0, ∞]`. -/
def worstTypeII {d : Type} [Fintype d] (S : Set (Matrix d d ℂ)) (T : Matrix d d ℂ) : ENNReal :=
  ⨆ σ ∈ S, ENNReal.ofReal (σ * T).trace.re

/-- `β^ε_n(ρ‖S) = inf_{0 ≤ T ≤ 1} {sup_{σ ∈ S} tr[σT] : tr[ρT] ≥ 1 − ε}`, Equation (156). -/
def steinBeta {d : Type} [Fintype d] [DecidableEq d] (ε : ℝ) (ρ : Matrix d d ℂ)
    (S : Set (Matrix d d ℂ)) : ENNReal :=
  ⨅ (T : Matrix d d ℂ) (_ : T.PosSemidef ∧ (1 - T).PosSemidef ∧ 1 - ε ≤ (ρ * T).trace.re),
    worstTypeII S T

end RegChannelRenyi


