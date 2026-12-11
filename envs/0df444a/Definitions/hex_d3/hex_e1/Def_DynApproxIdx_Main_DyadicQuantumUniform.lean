-- Prove2me | Definitions.hex_d3.hex_e1.Def_DynApproxIdx_Main_DyadicQuantumUniform
-- name    : DynApproxIdx_Main_DyadicQuantumUniform
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:05:12.676167+00:00
-- url     : https://prove2.me/theorems/d3e1593c-720a-5145-a0b0-beb01803408f
-- title:
--   Keep the factorial quota base independent of confidence
-- statement:
--   An additive confidence-dependent rank shift increases the build quota by a multiplicative constant while preserving a uniform exponential base.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_54.hex_63.Def_DynApproxIdx_Main_NativeDyadicQuantum

namespace DynApproxIdx.Main.DyadicQuantumUniform
open NativeDyadicQuantum (rounded)

/-- An additive increase in the discrete rank bound may depend on the
chosen confidence. The base of its exponential-in-k charge stays fixed. -/
def Spec : Prop :=
  ∀ (A offset s k : ℕ),2 ≤ A → 1 ≤ k → 2^k ≤ s →
    let L:=Real.logb 2 s
    let h:=Nat.clog 2 s
    (rounded (A*(h+offset)) k : ℝ) ≤
      (2*Real.exp offset)*((2*(A : ℝ))^k*L^k/(k.factorial : ℝ)) ∧
    ∀j ≤ k,rounded (A*(h+offset)) j+1 ≤ 2*4^(A*offset)*s^(4*A)
end DynApproxIdx.Main.DyadicQuantumUniform


