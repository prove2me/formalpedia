-- Prove2me | Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
-- name    : GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:52:12.799065+00:00
-- url     : https://prove2.me/theorems/c1fde6fd-0c0f-59b2-9dd4-5eabbd4c06ba
-- title:
--   Hecke Continued
-- statement:
--   Definitions and structural lemmas for Hecke Continued, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/HeckeContinued.lean

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def normalizedLFunction (s : ℂ) : ℂ :=
  (χ.discrNormConductor : ℂ) ^ (-(s / 2)) * (χ.gammaFactor s)⁻¹ * χ.completedLFunction s
open Classical in

def continuedLFunction : ℂ → ℂ :=
  if h : ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) then
    Function.update χ.normalizedLFunction (-((h.choose : ℂ) * I))
      (limUnder (𝓝[≠] (-((h.choose : ℂ) * I))) χ.normalizedLFunction)
  else χ.normalizedLFunction
section Trivial
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
end Trivial
end HeckeCharacter
end
end GroundTheory.Global


