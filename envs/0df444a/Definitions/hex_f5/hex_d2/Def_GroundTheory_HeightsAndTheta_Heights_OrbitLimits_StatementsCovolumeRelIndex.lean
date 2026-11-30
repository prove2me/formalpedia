-- Prove2me | Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:50.983162+00:00
-- url     : https://prove2.me/theorems/f5d21657-b718-503b-858a-0270f63fb9a6
-- title:
--   Statements Covolume Rel Index
-- statement:
--   Definitions and structural lemmas for Statements Covolume Rel Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCovolumeRelIndex.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MeasureTheory
def CovolumeRelIndex.Statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (L₁ L₂ : Submodule ℤ E) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂], L₁ ≤ L₂ →
      ZLattice.covolume L₁ μ = (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) * ZLattice.covolume L₂ μ
abbrev CovolumeRelIndex.stdLattice : Submodule ℤ (Fin 1 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 1)))
end GroundTheory.Heights₂.Heights.Targets


