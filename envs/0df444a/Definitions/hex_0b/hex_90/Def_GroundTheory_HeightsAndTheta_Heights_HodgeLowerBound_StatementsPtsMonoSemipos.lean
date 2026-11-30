-- Prove2me | Definitions.hex_0b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsMonoSemipos
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsMonoSemipos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:16:13.232104+00:00
-- url     : https://prove2.me/theorems/0b907b71-7028-5b06-b9e2-85459fbc2c42
-- title:
--   Statements Pts Mono Semipos
-- statement:
--   Definitions and structural lemmas for Statements Pts Mono Semipos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsPtsMonoSemipos.lean

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def PtsMonoSemipos.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (L : HermLine ι) (r : ℝ) (g₁ g₂ : ((Σ k, ι k) → ℂ) → ℝ) (N : Set ((Σ k, ι k) → ℂ)),
    IsArithVar P (e + 1) → IsSemipositiveH P L → 0 < r → IsPtsNull P e N →
    (∀ z ∈ mcPts P, z ∉ N → g₁ z ≤ g₂ z) →
    IsPtsIntegrable P (fun (_ : Fin e) z => Real.log (L.h z) / r) g₁ →
    IsPtsIntegrable P (fun (_ : Fin e) z => Real.log (L.h z) / r) g₂ →
    ptsIntegral P (fun (_ : Fin e) z => Real.log (L.h z) / r) g₁ ≤
      ptsIntegral P (fun (_ : Fin e) z => Real.log (L.h z) / r) g₂
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


