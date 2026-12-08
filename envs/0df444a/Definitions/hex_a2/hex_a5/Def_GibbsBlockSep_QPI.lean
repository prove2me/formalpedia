-- Prove2me | Definitions.hex_a2.hex_a5.Def_GibbsBlockSep_QPI
-- name    : GibbsBlockSep_QPI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:39.615065+00:00
-- url     : https://prove2.me/theorems/a2a5c215-9167-5539-99ef-09bf80c8b501
-- title:
--   Quasilocal perturbation of the identity (Definition A1), cyclic and open-chain windows
-- statement:
--   **Definition A1.** $X$ is a QPI with decay $\gamma$ anchored at the site $k$ if $X=\mathbb 1+\sum_{j=1}^NF_j$ with $\|F_j\|_\infty\le\gamma^j$ and $\operatorname{supp}F_j\subseteq[k-\lfloor j/2\rfloor,k+\lceil j/2\rceil-1]$.
--
--   * `IsQPI γ k X` is the ring version: the window is the cyclic interval of $j$ sites, labels modulo $N$.
--   * `IsQPIChainIn γ k lo X` is the open-chain version restricted to $[lo,N]$: $F_j$ is supported in the non-wrapping window intersected with $[lo,N]$.
--     * With $lo=1$ it is a QPI on the open chain $[1,N]$ (Lemma C2).
--     * With $lo=k_{j-1}+1$ it is a QPI anchored at $k_j$ "supported on $[k_{j-1}+1,N]$" (Lemma A1, Corollary A1).
--
--   This is not the published one-sided `ThermalMPSChain.IsQuasilocalPerturbation`, which is anchored at site 1 and builds $\gamma<1$ into the definition.
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Definition A1, p. 6

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- The cyclic window `[k - ⌊j/2⌋, k + ⌈j/2⌉ - 1]` of `j` sites around the site with label `k`
(Definition A1, Eq. (A1)), labels modulo `N`. `⌈j/2⌉ = (j + 1) / 2` for natural `j`. -/
def qpiWindow (N : ℕ) [NeZero N] (k : ℤ) (j : ℕ) : Finset (Fin N) :=
  cyc N (k - ((j / 2 : ℕ) : ℤ)) (k + (((j + 1) / 2 : ℕ) : ℤ) - 1)

/-- Definition A1 on the ring: `X` is a quasilocal perturbation of the identity (QPI) with decay `γ`
anchored at the site with label `k` if `X = 1 + ∑_{j=1}^N F_j` with `‖F_j‖_∞ ≤ γ^j` and
`supp(F_j) ⊆ [k - ⌊j/2⌋, k + ⌈j/2⌉ - 1]`, the cyclic interval of `j` sites (labels modulo `N`). -/
def IsQPI {N : ℕ} [NeZero N] (γ : ℝ) (k : ℤ) (X : Op N) : Prop :=
  ∃ F : ℕ → Op N,
    (∀ j ∈ Finset.Icc 1 N,
      IsSupportedOn (F j) (qpiWindow N k j : Set (Fin N)) ∧ opNorm (F j) ≤ γ ^ j) ∧
    X = 1 + ∑ j ∈ Finset.Icc 1 N, F j

/-- Definition A1 on the open chain `[1, N]`, restricted to `[lo, N]`: `X = 1 + ∑_{j=1}^N F_j` with
`‖F_j‖_∞ ≤ γ^j` and `F_j` supported in the non-wrapping window `[k - ⌊j/2⌋, k + ⌈j/2⌉ - 1]`
intersected with `[lo, N]`. With `lo = 1` this is a QPI anchored at `k` on the open chain
(Lemma C2); with `lo = k_{j-1} + 1` it is a QPI anchored at `k_j` and "supported on
`[k_{j-1} + 1, N]`" (Lemma A1, Corollary A1), whose decay windows do not wrap around the ring. -/
def IsQPIChainIn {N : ℕ} (γ : ℝ) (k lo : ℤ) (X : Op N) : Prop :=
  ∃ F : ℕ → Op N,
    (∀ j ∈ Finset.Icc 1 N,
      IsSupportedOn (F j)
        (chainWin N (max (k - ((j / 2 : ℕ) : ℤ)) lo) (k + (((j + 1) / 2 : ℕ) : ℤ) - 1) :
          Set (Fin N)) ∧
      opNorm (F j) ≤ γ ^ j) ∧
    X = 1 + ∑ j ∈ Finset.Icc 1 N, F j

end GibbsBlockSep


