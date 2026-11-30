-- Prove2me | Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:28.647764+00:00
-- url     : https://prove2.me/theorems/9927760c-510c-5fcf-872f-3c9dca5e3fb1
-- title:
--   Statements An Res To Analytic Res
-- statement:
--   Definitions and structural lemmas for Statements An Res To Analytic Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsAnResToAnalyticRes.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped Manifold ContDiff
noncomputable section
def AnResToAnalyticRes.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ),
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (Fin D → ℂ) M) (_ : IsManifold 𝓘(ℂ, Fin D → ℂ) ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (f : M → Ix κ → ℂ) (dV : Measure M),
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.IsAnalyticRes (coordIdeal ℤ d.x) D f ∧
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.IsSmoothVolume D dV ∧
      (∀ n : ℕ, chi d.x d.m (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure f dV) n = resChi d n) ∧
      ∀ (n : ℕ) (g : MvPolynomial (Ix κ) ℤ), g.IsHomogeneous n →
        l2Norm d.m (Int.castRingHom ℂ) (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure f dV) n g =
          resolutionSectionL2Norm d n g
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


