-- Prove2me | Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomeomorphWittFlagCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomeomorphWittFlagCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:49:34.223478+00:00
-- url     : https://prove2.me/theorems/65a5df5e-b47b-5a50-900b-75e4b68fe679
-- title:
--   Exists Homeomorph Witt Flag Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Homeomorph Witt Flag Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHomeomorphWittFlagCoordinates.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_49.hex_88.Thm_GlobalTheory_MixPer_flag_jacobi_structure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MixPer
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
def flagCoordMap (d : HypDec S S₀ ρ) (p : UX D ρ × (Mx D ρ S₀.rank × skewA D ρ)) : flagN d :=
  ⟨d.levi p.1.1 * (d.nB p.2.1 * d.nC p.2.2),
    ((flag_jacobi_structure D S S₀ ρ d).1 _).2 ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
end GlobalTheory.MixPer
namespace GlobalTheory.MixPer
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
end GlobalTheory.MixPer
namespace GlobalTheory.MixPer
end GlobalTheory.MixPer


