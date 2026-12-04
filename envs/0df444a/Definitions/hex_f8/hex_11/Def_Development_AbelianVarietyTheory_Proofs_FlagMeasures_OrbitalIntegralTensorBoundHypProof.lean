-- Prove2me | Definitions.hex_f8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralTensorBoundHypProof
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralTensorBoundHypProof
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:28:11.172018+00:00
-- url     : https://prove2.me/theorems/f81129ae-2df0-5551-9f12-b3342f94c3e9
-- title:
--   Orbital Integral Tensor Bound Hyp Proof
-- statement:
--   Definitions and structural lemmas for Orbital Integral Tensor Bound Hyp Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbitalIntegralTensorBoundHypProof.lean

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_24.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PackageTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions
namespace GlobalTheory.TensHS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TensHS


