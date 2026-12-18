-- Prove2me | Definitions.hex_ec.hex_77.Def_AuctionDualityCert_LiftedKernel
-- name    : AuctionDualityCert_LiftedKernel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:51.280979+00:00
-- url     : https://prove2.me/theorems/ec774830-cc46-596a-bc32-465c490f1ee2
-- title:
--   Conditional densities $s_i$, the lifted kernel (Definition 9) and cell means $\zeta_{ij}$
-- statement:
--   For bidder $i$, $s_i(v_i)=f_i(v_i)/f^{\mathcal G}_i(R(v_i))$ and $s_{-i}(v_{-i})=f_{-i}(v_{-i})/f^{\mathcal G}_{-i}(R(v_{-i}))=\prod_{k\ne i}s_k(v_k)$. Given a discrete dual $\lambda^{\mathcal G}$ and $t_{-i}=R(v_{-i})$, the lifted kernel is
--   $\lambda_i^{v_{-i}}(v_i,A)=s_{-i}(v_{-i})s_i(v_i)\sum_{t_i'}\lambda_i^{\mathcal G,t_{-i}}(R(v_i),t_i')\int_{A\cap C_i(t_i')}s_i(u_i)\,du_i$ (24) and $\lambda_i^{v_{-i}}(v_i,\{\varnothing\})=s_{-i}(v_{-i})s_i(v_i)\lambda_i^{\mathcal G,t_{-i}}(R(v_i),\varnothing)$ (25). The cell mean is $\zeta_{ij}(t_i)=\int_{C_i(t_i)}u_{ij}s_i(u_i)\,du_i$.
--
--   **Formalization Note** $t_i'$ ranges over the discrete types $\mathrm{supp}(D^{\mathcal G}_i)$ (the LP's variables). Where $R(v)$ is not a discrete type profile (a zero-mass grid point, where $f=0$ a.e.) the kernel is $0$; Lean's division gives $s_i=0$ where $f^{\mathcal G}_i(R(v_i))=0$.
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 4.2, Definition 9, Eqs. (24)-(25), p. 11; Section 4.4, p. 13

import Mathlib
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_bd.hex_e2.Def_AuctionDualityCert_Kernel

open MeasureTheory
open scoped ENNReal

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- The conditional density `s_i(v_i) = f_i(v_i) / f^G_i(R(v_i))` of bidder `i` within its cell
(arXiv:2606.10112v1, Section 4.2, p. 11), on the grid with `Δ = v_max/ρ`.

**Formalization Note** Where `f^G_i(R(v_i)) = 0` Lean's division gives `0`; there `f_i = 0` a.e. -/
noncomputable def condDens {n m : ℕ} (M : ValueModel n m) (ρ : ℕ) (i : Fin n) (u : Fin m → ℝ) : ℝ :=
  M.f i u / cellMass M ρ i (roundVec (M.vmax / ρ) u)

/-- `s_{-i}(v_{-i}) = f_{-i}(v_{-i}) / f^G_{-i}(R(v_{-i})) = ∏_{k ≠ i} s_k(v_k)` (arXiv:2606.10112v1,
Section 4.2, p. 11). -/
noncomputable def condDensOthers {n m : ℕ} (M : ValueModel n m) (ρ : ℕ) (i : Fin n)
    (v : Fin n → Fin m → ℝ) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, condDens M ρ k (v k)

/-- The **lifted kernel** of a discrete dual solution `λ^G` on the grid `G_Δ` (arXiv:2606.10112v1,
Definition 9, Eqs. (24)–(25), p. 11): with `t_{-i} = R(v_{-i})`,
`λ_i^{v_{-i}}(v_i, A) = s_{-i}(v_{-i}) s_i(v_i) ∑_{t_i'} λ_i^{G,t_{-i}}(R(v_i), t_i') ∫_{A ∩ C_i(t_i')} s_i(u_i) du_i`
and `λ_i^{v_{-i}}(v_i, {∅}) = s_{-i}(v_{-i}) s_i(v_i) λ_i^{G,t_{-i}}(R(v_i), ∅)`.

**Formalization Note** `t_i'` ranges over bidder `i`'s discrete types `supp(D^G_i)` (the LP's
variables). When `R(v)` is not a discrete type profile (a grid point of zero mass, where `f = 0` a.e.),
the kernel is `0`. Coefficients enter through `ENNReal.ofReal` (they are nonnegative for `λ^G ≥ 0`). -/
noncomputable def liftedKernel {n m : ℕ} (M : ValueModel n m) (ρ : ℕ) (E : FiniteSetting n m)
    (lamG : DualVar E) : DualKernel n m where
  kernel i v :=
    if h : ∀ k, roundVec (M.vmax / ρ) (v k) ∈ E.S k then
      ∑ t' : E.S i,
        ENNReal.ofReal (condDensOthers M ρ i v * condDens M ρ i (v i) *
            lamG i (fun k => ⟨roundVec (M.vmax / ρ) (v k), h k⟩) (some t')) •
          (volume.restrict (cell m M.vmax ρ t')).withDensity
            (fun u => ENNReal.ofReal (condDens M ρ i u))
    else 0
  sink i v :=
    if h : ∀ k, roundVec (M.vmax / ρ) (v k) ∈ E.S k then
      ENNReal.ofReal (condDensOthers M ρ i v * condDens M ρ i (v i) *
        lamG i (fun k => ⟨roundVec (M.vmax / ρ) (v k), h k⟩) none)
    else 0

/-- The cell conditional mean `ζ_ij(t_i) = E[v_ij | R_i(v_i) = t_i] = ∫_{C_i(t_i)} u_ij s_i(u_i) du_i`
(arXiv:2606.10112v1, Section 4.4, p. 13). -/
noncomputable def cellMean {n m : ℕ} (M : ValueModel n m) (ρ : ℕ) (i : Fin n) (t : Fin m → ℝ)
    (j : Fin m) : ℝ :=
  ∫ u in cell m M.vmax ρ t, u j * condDens M ρ i u

end AuctionDualityCert


