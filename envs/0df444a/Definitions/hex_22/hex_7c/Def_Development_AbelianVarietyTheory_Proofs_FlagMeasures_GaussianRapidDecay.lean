-- Prove2me | Definitions.hex_22.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianRapidDecay
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianRapidDecay
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:40:02.10052+00:00
-- url     : https://prove2.me/theorems/227c0879-a781-5426-868b-690edd8ad7b3
-- title:
--   Gaussian Rapid Decay
-- statement:
--   Definitions and structural lemmas for Gaussian Rapid Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianRapidDecay.lean

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_b2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArchAdeleTensorEquivComplexCmType
import Definitions.hex_60.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.GaussDecay
end GlobalTheory.GaussDecay


