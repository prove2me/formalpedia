-- Prove2me | Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:39.740883+00:00
-- url     : https://prove2.me/theorems/069b61bb-27a2-5337-95dd-51f32f3a5308
-- title:
--   Measurable Res Pt Hsm Proj Line
-- statement:
--   Definitions and structural lemmas for Measurable Res Pt Hsm Proj Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MeasurableResPtHsmProjLine.lean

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
def ResChiSymMeasure.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ),
    Measurable (resPt d) → ∀ n : ℕ,
      resChi d n = chi d.x d.m (IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure (resPt d) d.dV) n
def ResolutionL2SymmetricMeasure.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ),
    Measurable (resPt d) → ∀ (n : ℕ) (f : MvPolynomial (Ix κ) ℤ), f.IsHomogeneous n →
      resolutionSectionL2Norm d n f = IndefiniteRowSideFullHecke.HilbertSamuel.secNorm d.x d.m (IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure (resPt d) d.dV) n
        (aeval d.x f)
namespace ProjLine
attribute [local instance] projectiveLineMeasurableSpace
end ProjLine
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


