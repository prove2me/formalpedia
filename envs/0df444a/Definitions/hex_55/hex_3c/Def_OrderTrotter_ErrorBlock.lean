-- Prove2me | Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock
-- name    : OrderTrotter_ErrorBlock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:22.427633+00:00
-- url     : https://prove2.me/theorems/553c354f-b9f1-5643-9d58-dc75ae722785
-- title:
--   The leading-order Trotter error $\tilde A_{p,\pi}$ and the canonical error blocks $\tilde A_{p,\pi,j}$
-- statement:
--   For a window $W$ of labels let $S^{(p)}_{\pi,W}$ be $S^{(p)}_\pi$ with every gate of label $\notin W$ deleted and $E_W$ the $\tau^{p+1}$ Taylor coefficient at $\tau=0$ of $e^{-iH_W\tau}-S^{(p)}_{\pi,W}(\tau)$. The leading-order error is $\tilde A_{p,\pi}=\tau^{p+1}E_{[1,n]}$ (for $W=[1,n]$ the window error is $\mathcal A_{p,\pi}=e^{-iH\tau}-S^{(p)}_\pi(\tau)$, Eq. (14)), and the error block starting at $j$ is $\tilde A_{p,\pi,j}=E_{[j,\min(j+p,n)]}-E_{[j+1,\min(j+p,n)]}$ (independent of $\tau$).
--
--   **Formalization Note** The paper's blocks (19) are sums $\sum\gamma_{L,c}L$ over connected nested commutators with smallest label $j$, with non-unique $\gamma$. $E_W$ collects the leading-order terms whose term support lies in $W$ (deleting gates and terms outside $W$ sets those variables to $0$); disconnected commutators vanish and a connected commutator of $p+1$ terms with smallest label $j$ lies in $[j,j+p]$, so the difference is exactly the $j$-summand of (18). This is the route of Eq. (23).
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Eqs. (14), (17)-(19), p. 6

import Mathlib
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_c7.hex_4e.Def_OrderTrotter_ProductFormula

set_option autoImplicit false

/-!
The leading-order Trotter error of a permuted Suzuki formula and its error blocks
(arXiv:2610.03672v1, Eqs. (14), (17)-(19), p. 6; Eq. (23), p. 7).

The paper writes the leading-order error as `Ã_{p,c} = τ^{p+1} ∑_j Ã_{p,c,j}` with
`Ã_{p,c,j} = ∑_k ∑_{L ∈ NC_{p+1}(j,j+k)} γ_{L,c} L`, the sum of the connected nested commutators
of `p + 1` terms whose smallest label is `j`. The coefficients `γ` are not unique, so the blocks
are defined canonically through window errors: for a window `W` of labels, `E_W` is the
`τ^{p+1}` Taylor coefficient at `τ = 0` of `e^{−i H_W τ} − S^{(p)}_{π,W}(τ)`, where
`S^{(p)}_{π,W}` is `S^{(p)}_π` with every gate of label `∉ W` deleted; then
`Ã_{p,π,j} := E_{[j, min(j+p,n)]} − E_{[j+1, min(j+p,n)]}` (the terms of the window error
containing `H_j`; this is the route of Eq. (23)).
-/

namespace OrderTrotter

/-- `S^{(p)}_{π,W}(τ)`: the `π`-permuted Suzuki formula on the chain with every gate whose label
is not in `W` deleted. -/
noncomputable def suzukiWin (n : ℕ) (h : ℕ → TwoQubit) (p : ℕ) (π : Equiv.Perm (Fin n))
    (W : Finset ℕ) (τ : ℝ) : Op n :=
  prodFormula (term n h) (keep (· ∈ W) (suzukiList p (seq π))) τ

/-- The window error `e^{−i H_W τ} − S^{(p)}_{π,W}(τ)`. For `W = {1,…,n}` this is the additive
Trotter error `A_{p,π} = e^{−iHτ} − S^{(p)}_π(τ)` of Eq. (14). -/
noncomputable def winErr (n : ℕ) (h : ℕ → TwoQubit) (p : ℕ) (π : Equiv.Perm (Fin n))
    (W : Finset ℕ) (τ : ℝ) : Op n :=
  evol (Hwin n h W) τ - suzukiWin n h p π W τ

/-- `E_W`: the `τ^{p+1}` Taylor coefficient at `τ = 0` of the window error,
`(d/dτ)^{p+1} (e^{−i H_W τ} − S^{(p)}_{π,W}(τ))|_{τ=0} / (p+1)!`. -/
noncomputable def winCoeff (n : ℕ) (h : ℕ → TwoQubit) (p : ℕ) (π : Equiv.Perm (Fin n))
    (W : Finset ℕ) : Op n :=
  (((p + 1).factorial : ℝ)⁻¹) • iteratedDeriv (p + 1) (winErr n h p π W) 0

/-- The error block `Ã_{p,π,j}` starting at `j` (Eq. (19)), `τ`-independent:
`E_{[j, min(j+p,n)]} − E_{[j+1, min(j+p,n)]}`. -/
noncomputable def errBlock (n : ℕ) (h : ℕ → TwoQubit) (p : ℕ) (π : Equiv.Perm (Fin n))
    (j : ℕ) : Op n :=
  winCoeff n h p π (Finset.Icc j (min (j + p) n)) - winCoeff n h p π (Finset.Icc (j + 1) (min (j + p) n))

/-- The leading-order additive Trotter error `Ã_{p,π} = τ^{p+1} E_{[1,n]}` (the `τ^{p+1}` part of
`A_{p,π} = e^{−iHτ} − S^{(p)}_π(τ)`). -/
noncomputable def leadErr (n : ℕ) (h : ℕ → TwoQubit) (p : ℕ) (π : Equiv.Perm (Fin n))
    (τ : ℝ) : Op n :=
  ((τ ^ (p + 1) : ℝ) : ℂ) • winCoeff n h p π (Finset.Icc 1 n)

end OrderTrotter


