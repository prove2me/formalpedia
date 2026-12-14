-- Prove2me | Definitions.hex_5b.hex_cd.Def_DynApproxIdx_Main_NativeFallbackWindowBudget
-- name    : DynApproxIdx_Main_NativeFallbackWindowBudget
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:34:56.78717+00:00
-- url     : https://prove2.me/theorems/5bcd38f7-ecc1-5d95-8fca-25747b240848
-- title:
--   Uniform time and space overhead of the bounded fallback
-- statement:
--   There is an absolute constant $D>0$ such that, writing $L=\log_2 s$, every restricted sequence with $k\ge1$ has fallback edit cost at most $DL^2$ and total fallback ledger charge excluding the preexisting index at most $DsL^2$. If the index already fits $KsFL^e$ with $c\ge1$, $F=c^kL^k/k!$ and $e\ge2$, then the entire ledger fits
--   $$(K+D)sFL^e.$$
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_fc.hex_9c.Def_DynApproxIdx_Main_NativeFallbackWindowCapacity

namespace DynApproxIdx.Main.NativeFallbackWindowBudget
open NativeFallbackWindowCapacity (arena perEdit peak)
open NativeFallbackImage (editCost)

/-- A single constant absorbs the raw edit time and all fallback ledger
charges. The bound on X is the contribution of the preexisting index. -/
def Spec : Prop :=
  ∃ D : ℝ, 0 < D ∧
  ∀ (k s : ℕ) (σ : List Op), 1 ≤ k → RestrictedSeq k s σ →
    let M := maxLen k σ + k + 1
    let L := Real.logb 2 s
    let N := σ.length
    let E := perEdit s M
    let C := peak s M
    (editCost (arena s) M : ℝ) ≤ D * L^2 ∧
    ((129+N*E+2*M+8+C : ℕ) : ℝ) ≤ D * s * L^2 ∧
    ∀ (c : ℝ) (e : ℕ) (K : ℝ) (X : ℕ), 1 ≤ c → 2 ≤ e →
      let F := c^k * L^k / (Nat.factorial k : ℝ)
      (X : ℝ) ≤ K * s * F * L^e →
      ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ (K+D) * s * F * L^e

end DynApproxIdx.Main.NativeFallbackWindowBudget


