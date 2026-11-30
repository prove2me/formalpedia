-- Prove2me | Definitions.hex_a2.hex_1e.Def_HADA_Param
-- name    : HADA_Param
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:01:10.236064+00:00
-- url     : https://prove2.me/theorems/a21e3635-4389-574a-b456-ae4ce1d66220
-- title:
--   Parameter choices of the hierarchical ADA mechanism
-- statement:
--   The parameter choices of Sections 3.2–3.3 for accuracy $\alpha$, failure probability $\xi$ and $k$ queries:
--
--   1. $p$ is the least $p\ge2$ with $4p\le2^{p-2}\alpha$, i.e. $4^{p-2}(\alpha/(4p))^2\ge1$, and $\tau=\alpha/(4p)$;
--   2. $B_e=\lceil32/(4^e\tau^2)\rceil$, $C_j$ the component counts of Equation (15), $\varepsilon_j=1/(2^j\sqrt p)$ for learned blocks and $\varepsilon_{p-1}=\tau/512$;
--   3. $\delta=\tau\xi/(4096(p+1))$, fuel $F=(2p-1)(k+\lceil16/\tau^2\rceil+1)+1$, $K$ the number of noise coordinates, $L=\ln\frac{2K(p+1)}{\xi\delta}$ and $b=\tau/(256L)$;
--   4. block sizes $n_j=\big\lceil\max\big(128\sqrt{C_jL}/(b\varepsilon_j),\,2^{22}L/\tau^2\big)\big\rceil$, $N=\sum_jn_j$, noise grid $\gamma=1/N$ and scale $\sigma=4bN$ (grid units, so that $\gamma\sigma=4b$).
--
--   `mkPrm α ξ k` collects them into the mechanism's parameter record.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Section 3.2–3.3 parameter choices (pp.13–16), Equation (15) and proof of Theorem 3.7 (pp.24–25), proof of Theorem 3.8 (p.16)

import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

namespace HADA

/-! Parameter choices (Sections 3.2–3.3) for `α, ξ ∈ (0, 1/20]` and `k ≥ 1`. -/

/-- Number of blocks: the least `p ≥ 2` with `4^{p-2} (α/(4p))² ≥ 1`, i.e. `4p ≤ 2^{p-2} α`. -/
noncomputable def pOf (α : ℝ) : ℕ := sInf {p : ℕ | 2 ≤ p ∧ 4 * (p : ℝ) ≤ 2 ^ (p - 2) * α}
noncomputable def τOf (α : ℝ) : ℝ := α / (4 * pOf α)
noncomputable def BOf (α : ℝ) (e : ℕ) : ℕ := ⌈32 / ((4 : ℝ) ^ e * τOf α ^ 2)⌉₊
def CjOf (p k : ℕ) (B : ℕ → ℕ) (j : ℕ) : ℕ :=
  (if j = 0 then k else 0) + (if 1 ≤ j then B (j - 1) else 0) + (if j + 1 < p then B j else 0)
noncomputable def epsOf (α : ℝ) (j : ℕ) : ℝ :=
  if j + 1 < pOf α then 1 / (2 ^ j * Real.sqrt (pOf α)) else τOf α / 512
noncomputable def δOf (α ξ : ℝ) : ℝ := τOf α * ξ / (4096 * (pOf α + 1))
noncomputable def FOf (α : ℝ) (k : ℕ) : ℕ := (2 * pOf α - 1) * (k + ⌈16 / τOf α ^ 2⌉₊ + 1) + 1
noncomputable def KOf (α : ℝ) (k : ℕ) : ℕ := (k + pOf α * BOf α 0) * (FOf α k + 1)
noncomputable def LOf (α ξ : ℝ) (k : ℕ) : ℝ :=
  Real.log (2 * KOf α k * (pOf α + 1) / (ξ * δOf α ξ))
noncomputable def bOf (α ξ : ℝ) (k : ℕ) : ℝ := τOf α / (256 * LOf α ξ k)
noncomputable def nOf (α ξ : ℝ) (k : ℕ) (j : ℕ) : ℕ :=
  ⌈max (128 * Real.sqrt (CjOf (pOf α) k (BOf α) j * LOf α ξ k) / (bOf α ξ k * epsOf α j))
      (2 ^ 22 * LOf α ξ k / τOf α ^ 2)⌉₊
noncomputable def NOf (α ξ : ℝ) (k : ℕ) : ℕ := ∑ j : Fin (pOf α), nOf α ξ k j

noncomputable def mkPrm (α ξ : ℝ) (k : ℕ) : Prm where
  p := pOf α
  k := k
  τ := τOf α
  γ := 1 / (NOf α ξ k : ℝ)
  σ := 4 * bOf α ξ k * NOf α ξ k
  n := fun j => nOf α ξ k j
  B := BOf α
  Bmax := BOf α 0
  F := FOf α k

end HADA


