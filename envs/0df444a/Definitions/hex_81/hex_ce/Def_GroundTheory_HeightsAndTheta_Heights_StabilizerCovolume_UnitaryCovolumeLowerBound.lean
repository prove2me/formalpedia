-- Prove2me | Definitions.hex_81.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_UnitaryCovolumeLowerBound
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_UnitaryCovolumeLowerBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:45:27.635718+00:00
-- url     : https://prove2.me/theorems/81ce174d-eb89-5016-bc52-46f52c41eed9
-- title:
--   Unitary Covolume Lower Bound
-- statement:
--   Definitions and structural lemmas for Unitary Covolume Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/UnitaryCovolumeLowerBound.lean

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_bf.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
import Definitions.hex_32.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsTer
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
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
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
def UnitaryCovolumeLowerBound.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] (D : FullerData II Ψ K ι Ω E Em),
    ULamOne.Statement D
end GroundTheory.Heights₂.Heights.NineStatements


