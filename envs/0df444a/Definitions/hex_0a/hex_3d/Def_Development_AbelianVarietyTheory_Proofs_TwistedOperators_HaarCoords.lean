-- Prove2me | Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarCoords
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarCoords
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T02:25:48.726061+00:00
-- url     : https://prove2.me/theorems/0a3d9398-96fe-5026-ae7c-1dde96c69ab3
-- title:
--   Haar Coords
-- statement:
--   Definitions and structural lemmas for Haar Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HaarCoords.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomeomorphWittFlagCoordinates
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslNBPreserves
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslNC
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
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
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.HaarCoords
end GlobalTheory.HaarCoords
end


