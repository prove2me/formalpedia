-- Prove2me | Definitions.hex_bd.hex_e2.Def_AuctionDualityCert_Kernel
-- name    : AuctionDualityCert_Kernel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:38.002174+00:00
-- url     : https://prove2.me/theorems/bde26d35-163d-5e95-91ee-aab2ae92de40
-- title:
--   Dual kernels (Definition 8), continuous flow conservation (23) and continuous virtual values (26)
-- statement:
--   A dual kernel assigns to each bidder $i$, a.e. $v_{-i}$ and each $v_i$ a finite measure $\lambda_i^{v_{-i}}(v_i,\cdot)$ on $V_i\cup\{\varnothing\}$, measurable in $v_i$ (Definition 8). It *conserves flow* if for every $i$, a.e. $v_{-i}$ and a.e. $v_i$, $\lambda_i^{v_{-i}}(v_i,V_i\cup\{\varnothing\})=f(v_i,v_{-i})+\int_{V_i}\lambda_i^{v_{-i}}(u_i,dv_i)\,du_i$ (Eq. (23)). Its virtual value is $\Phi^\lambda_{ij}(v)=v_{ij}-\frac1{f(v)}\int_{V_i}(u_{ij}-v_{ij})\lambda_i^{v_{-i}}(u_i,dv_i)\,du_i$ for a.e. $v$ with $f(v)>0$ (Eq. (26)).
--
--   **Formalization Note** The kernel is a measure on $V_i$ plus a sink mass. Eq. (23) is printed with $\lambda_i^{v_{-i}}(v_i,V\cup\{\varnothing\})$; the measure lives on $V_i\cup\{\varnothing\}$, so $V$ is read as $V_i$ (a notational correction; the proofs of Lemmas 10 and 11 use $V_i$). The inflow term is the density of the inflow measure $A\mapsto\int_{V_i}\lambda_i^{v_{-i}}(u_i,A)\,du_i$, so (23) is stated as the equality of measures on $V_i$: outflow density $\cdot$ Lebesgue $=f(\cdot,v_{-i})\cdot$ Lebesgue $+$ inflow measure. The integral in (26) is the density of a signed measure, written as the difference of two Radon–Nikodym derivatives; since $\Phi^\lambda$ is defined only a.e., `IsVirtualValue` says a jointly measurable `Phi` is a version of it. Definition 8's conditions are required for every $v_{-i}$ (a kernel defined a.e. is extended by $0$).
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Definition 8 and Eq. (23), p. 11; Eq. (26), p. 11

import Mathlib
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete

open MeasureTheory
open scoped ENNReal

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- A continuous **dual kernel** (arXiv:2606.10112v1, Definition 8, p. 11): for each bidder `i` and
profile `v` (which carries `v_{-i}` and `v_i`), `kernel i v` is the restriction to `V_i` of the measure
`λ_i^{v_{-i}}(v_i, ·)` on `V_i ∪ {∅}` and `sink i v = λ_i^{v_{-i}}(v_i, {∅})`. -/
structure DualKernel (n m : ℕ) where
  kernel : Fin n → (Fin n → Fin m → ℝ) → Measure (Fin m → ℝ)
  sink : Fin n → (Fin n → Fin m → ℝ) → ℝ≥0∞

/-- The conditions of Definition 8 (arXiv:2606.10112v1, p. 11): for each `v_i`, `A ↦ λ_i^{v_{-i}}(v_i, A)`
is a finite measure on `V_i ∪ {∅}`, and for each measurable `A`, `v_i ↦ λ_i^{v_{-i}}(v_i, A)` is
measurable.

**Formalization Note** The page asks this for almost every `v_{-i}`; it is asked here for every `v_{-i}`
(a kernel given for a.e. `v_{-i}` is extended by the zero kernel, which changes no a.e. statement).
The measure part is carried by `V_i` (`kernel i v (V_iᶜ) = 0`). -/
def IsDualKernel {n m : ℕ} (M : ValueModel n m) (lam : DualKernel n m) : Prop :=
  ∀ i v, IsFiniteMeasure (lam.kernel i v) ∧ lam.sink i v < ∞ ∧
    lam.kernel i v (valSet m M.vmax)ᶜ = 0 ∧
    (∀ A, MeasurableSet A → Measurable fun u => lam.kernel i (Function.update v i u) A) ∧
    Measurable fun u => lam.sink i (Function.update v i u)

/-- **Continuous flow conservation** (arXiv:2606.10112v1, Eq. (23), p. 11, with `V` read as `V_i`):
for every bidder `i` and almost every `v_{-i}`, for almost every `v_i`,
`λ_i^{v_{-i}}(v_i, V_i ∪ {∅}) = f(v_i, v_{-i}) + ∫_{V_i} λ_i^{v_{-i}}(u_i, dv_i) du_i`.

**Formalization Note** The inflow term is the density at `v_i` of the inflow measure
`A ↦ ∫_{V_i} λ_i^{v_{-i}}(u_i, A) du_i`; the pointwise a.e. identity of densities is stated as the
equality of measures on `V_i`: (outflow density)·Leb = f(·, v_{-i})·Leb + inflow measure. "Almost every
`v_{-i}`" is "almost every profile `v ∈ V`" (the condition does not depend on `v_i`). -/
def FlowConserves {n m : ℕ} (M : ValueModel n m) (lam : DualKernel n m) : Prop :=
  ∀ i, ∀ᵐ v ∂(volume.restrict (profileSpace n m M.vmax)),
    (volume.restrict (valSet m M.vmax)).withDensity
        (fun u => lam.kernel i (Function.update v i u) (valSet m M.vmax) +
          lam.sink i (Function.update v i u)) =
      (volume.restrict (valSet m M.vmax)).withDensity
          (fun u => ENNReal.ofReal (jointDensity M (Function.update v i u))) +
        (volume.restrict (valSet m M.vmax)).bind (fun u => lam.kernel i (Function.update v i u))

/-- `Phi` is (a version of) the **continuous virtual value** of the kernel `λ` (arXiv:2606.10112v1,
Eq. (26), p. 11): for almost every `v` with `f(v) > 0`,
`Φ^λ_ij(v) = v_ij − (1/f(v)) ∫_{V_i} (u_ij − v_ij) λ_i^{v_{-i}}(u_i, dv_i) du_i`, where the integral is
the density at `v_i` of the signed measure `A ↦ ∫_{V_i} ∫_A (u_ij − y_ij) λ_i^{v_{-i}}(u_i, dy) du_i`.

**Formalization Note** That density is written as the difference of the Radon–Nikodym derivatives
(w.r.t. Lebesgue measure on `V_i`) of `ν₁(A) = ∫_{V_i} u_ij λ(u_i, A) du_i` and
`ν₂(A) = ∫_{V_i} ∫_A y_ij λ(u_i, dy) du_i`. Since the page's `Φ^λ` is only defined almost everywhere,
a version is any jointly measurable `Phi` that agrees with this formula, for almost every `v_{-i}`, at
almost every `v_i` with `f(v) > 0`. -/
def IsVirtualValue {n m : ℕ} (M : ValueModel n m) (lam : DualKernel n m)
    (Phi : (Fin n → Fin m → ℝ) → Fin n → Fin m → ℝ) : Prop :=
  ∀ i j, Measurable (fun v => Phi v i j) ∧
    ∀ᵐ v ∂(volume.restrict (profileSpace n m M.vmax)),
      ∀ᵐ u ∂(volume.restrict (valSet m M.vmax)),
        0 < jointDensity M (Function.update v i u) →
          Phi (Function.update v i u) i j =
            u j - (jointDensity M (Function.update v i u))⁻¹ *
              ((((volume.restrict (valSet m M.vmax)).bind
                    (fun y => ENNReal.ofReal (y j) • lam.kernel i (Function.update v i y))).rnDeriv
                  (volume.restrict (valSet m M.vmax)) u).toReal -
                (((volume.restrict (valSet m M.vmax)).bind
                    (fun y => (lam.kernel i (Function.update v i y)).withDensity
                      (fun z => ENNReal.ofReal (z j)))).rnDeriv
                  (volume.restrict (valSet m M.vmax)) u).toReal)

end AuctionDualityCert


