-- Prove2me | Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T02:26:06.032901+00:00
-- url     : https://prove2.me/theorems/6056bf49-7ca7-5027-ba3b-c279257813db
-- title:
--   PSegre Flag Cut Chart Section Chart
-- statement:
--   Definitions and structural lemmas for PSegre Flag Cut Chart Section Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
namespace SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
section Generic
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
def genPoly (y : (Σ k, ι k) → Ω) (w e : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E)
    (φ' : Fin M' → Module.Dual Ω E) (k : ℕ) :
    (Σ o, bundleIdx (bundleIdx ι M) M' o) → MvPolynomial (Fin N) Ω
  | ⟨none, l⟩ => ∑ i : Fin N, (if (i : ℕ) < k then ∑ m, X m * C (w.repr (e m) i) else 0) * C (φ' l (w i))
  | ⟨some none, l⟩ => ∑ i : Fin N, (if (i : ℕ) < k then ∑ m, X m * C (w.repr (e m) i) else 0) * C (φ l (w i))
  | ⟨some (some kk), i⟩ => C (y ⟨kk, i⟩)
end Generic
section Chart
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
end Chart
end SegreFlagCutChartSection
end
end GroundTheory.Heights₂.Heights.NumbersDVR


