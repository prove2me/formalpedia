-- Prove2me | Definitions.hex_d3.hex_97.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AveragingProjection
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AveragingProjection
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:18.414508+00:00
-- url     : https://prove2.me/theorems/d3978667-88a4-58b9-8186-e582bd9673d1
-- title:
--   Averaging Projection
-- statement:
--   Definitions and structural lemmas for Averaging Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
namespace PositivityTheory.jumpWindows
namespace AveragingProjection
section Avg
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
end Avg
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
def P (ψ : AddChar (Ad E) ℂ) (φ : XB E a) : Prop :=
  Good ψ (a - 1) φ ∧ ∀ γ g, φ (ratGL E a γ * g) = φ g
end AveragingProjection
end PositivityTheory.jumpWindows
end


