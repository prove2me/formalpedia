-- Prove2me | Definitions.hex_03.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsNonzero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:04:33.868875+00:00
-- url     : https://prove2.me/theorems/0311ac37-1e52-56e6-80e5-65e038c1bcd6
-- title:
--   Bessel Gap Exists Nonzero
-- statement:
--   Definitions and structural lemmas for Bessel Gap Exists Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselGapExistsNonzero.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_15.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselFunctionalSideGrowth
import Definitions.hex_9b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapIntegrabilityStatement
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
namespace GlobalTheory.BesselShape
end GlobalTheory.BesselShape


