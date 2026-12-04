-- Prove2me | Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:24.844614+00:00
-- url     : https://prove2.me/theorems/a1277c11-fa5c-59b8-bfd3-308b12fca718
-- title:
--   Dec Translate
-- statement:
--   Definitions and structural lemmas for Dec Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ExponentialGluing/DecTranslate.lean

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_49.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnFundamentalDomain
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace PositivityTheory.Rg.Rs.JExpNegGlue
section General
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
def Dec (μ : Measure G) (ρ : ℝ) (a : ℝ → G) (H : G → ℂ) : Prop :=
  Continuous H ∧ ∀ Q : Set G, IsCompact Q →
    Tendsto (fun t : ℝ => Real.exp (-(2 * ρ * t)) * ∫ g in Q, ‖H (a t * g)‖ ^ 2 ∂μ) atTop (𝓝 0)
variable (μ : Measure G) [μ.IsHaarMeasure] (ρ : ℝ) (a : ℝ → G)
end General
end PositivityTheory.Rg.Rs.JExpNegGlue
end


