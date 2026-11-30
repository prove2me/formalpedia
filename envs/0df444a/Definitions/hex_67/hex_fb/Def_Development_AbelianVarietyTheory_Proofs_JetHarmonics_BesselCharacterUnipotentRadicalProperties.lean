-- Prove2me | Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:50:43.236928+00:00
-- url     : https://prove2.me/theorems/67fb27b1-b7a3-4c9a-8d6d-e5bcdbc8d7d7
-- title:
--   Bessel Character Unipotent Radical Properties
-- statement:
--   Definitions and structural lemmas for Bessel Character Unipotent Radical Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselCharacterUnipotentRadicalProperties.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.BesselPsi
open Formalism.QuantumDeterminants
end GlobalTheory.BesselPsi


