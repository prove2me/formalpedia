-- Prove2me | Definitions.hex_b2.hex_89.Def_MultiSpinCounting_Positive_AlgTarget
-- name    : MultiSpinCounting_Positive_AlgTarget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:31:34.594332+00:00
-- url     : https://prove2.me/theorems/b289b6cb-b28b-5298-8a48-00d651d395fb
-- title:
--   Depth, precision and the estimate $\widehat Z$ of Theorem 1.4
-- statement:
--   Auxiliary quantities for the algorithm in the proof of Theorem 1.4 (pp. 17-18).
--
--   For a rational $\varepsilon>0$ written as $p/r$ in lowest terms, $\mathrm{invScale}(\varepsilon)=\lfloor r/p\rfloor+1$ is an integer with $1/\varepsilon\le\mathrm{invScale}(\varepsilon)\le 1/\varepsilon+1$. With $\mathrm{bit}(m)$ the binary length of $m$,
--
--   $$
--   \mathrm{sizeParam}(n,\varepsilon)=\mathrm{bit}(n)+\mathrm{bit}(\mathrm{invScale}(\varepsilon))+1=\Theta(\log(n/\varepsilon)),
--   $$
--
--   and for natural constants $c_R,c_P$ the recursion depth and rounding precision are $R=c_R\cdot\mathrm{sizeParam}(n,\varepsilon)$ and $P=c_P\cdot\mathrm{sizeParam}(n,\varepsilon)+3$, the logarithmic choices required by (4.6).
--
--   For a derived instance $\Psi$, a vertex $v$ and a spin $a$, $\mathrm{lowMarg}_{P,R}(\Psi,v,a)=\inf\{z_a : z\in\mathcal P_R(\Psi,v)\}$ is the smallest value of coordinate $a$ over the recursively computed polytope (precision $P$). Pinning every vertex to a fixed spin $a_0$ in vertex order, with $\Phi^{(j)}$ the instance in which $v_1,\dots,v_{j-1}$ are pinned, the estimate is
--
--   $$
--   \widehat Z=w(a_0,\dots,a_0)\prod_{j=1}^{n}\mathrm{lowMarg}_{P,R}(\Phi^{(j)},v_j,a_0)^{-1},
--   $$
--
--   exactly the quantity formed in the proof of Theorem 1.4 with $\widehat p_j$ the minimum of entry $\sigma(v_j)$ over $\mathcal P_R(\Phi^{(j)},v_j)$.
-- source:
--   Li and Yang, Spatial Mixing and Deterministic Approximate Counting of Multi-spin Systems beyond Bounded Degree Graphs, STOC 2027 submission #268, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/268.pdf, p. 16 (4.6) and p. 17 proof of Theorem 1.4

import Mathlib
import Definitions.hex_d6.hex_f1.Def_MultiSpinCounting_Positive_Polytopes

noncomputable section

namespace MultiSpinCounting.Positive

/-- The integer `⌊den/num⌋ + 1`, an integer proxy for `1/ε` with `1/ε ≤ invScale ε ≤ 1/ε + 1`
when `0 < ε`. -/
def invScale (ε : ℚ) : ℕ := ε.den / ε.num.natAbs + 1

/-- The size parameter `bit(n) + bit(⌈1/ε⌉) + 1`, of order `log (n/ε)`. -/
def sizeParam (n : ℕ) (ε : ℚ) : ℕ := Nat.size n + Nat.size (invScale ε) + 1

/-- Recursion depth `R = c_R · sizeParam(n, ε)`, of order `log (n/ε)`. -/
def depthOf (cR n : ℕ) (ε : ℚ) : ℕ := cR * sizeParam n ε

/-- Rounding precision `P = c_P · sizeParam(n, ε) + 3`, of order `log (n/ε)` and at least 3. -/
def precOf (cP n : ℕ) (ε : ℚ) : ℕ := cP * sizeParam n ε + 3

/-- The smallest value of the coordinate `a` over the computed polytope `P_R(Ψ, v)`. -/
def lowMarg {n q : ℕ} (P R : ℕ) (Ψ : Instance n q ℚ) (v : Fin n) (a : Fin q) : ℝ :=
  sInf ((fun z : Fin q → ℝ => z a) '' polytope P R Ψ v)

/-- The estimate of the proof of Theorem 1.4 (p. 17): pin every vertex to the spin `a0`,
replace each marginal `μ_{Φ^{(j)}}(v_j ← a0)` by its smallest value over the polytope
`P_R(Φ^{(j)}, v_j)`, and multiply the weight of the all-`a0` configuration by the inverses. -/
def zhatMath {n q : ℕ} (cR cP : ℕ) (a0 : Fin q) (Φ : Instance n q ℚ) (ε : ℚ) : ℝ :=
  weight (realInstance Φ) (fun _ => a0) *
    ∏ j : Fin n, (lowMarg (precOf cP n ε) (depthOf cR n ε)
      (outerPinned Φ (fun _ => a0) j.val) j a0)⁻¹

end MultiSpinCounting.Positive


