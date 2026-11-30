-- Prove2me | Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:25.552395+00:00
-- url     : https://prove2.me/theorems/28616c50-e7ac-5794-a172-40aa83fb09f6
-- title:
--   Fixes Wedge And Form
-- statement:
--   Definitions and structural lemmas for Fixes Wedge And Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FixesWedgeAndForm.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_91.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CompoundMatrixCauchyBinetPropertiesStatement
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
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
namespace GlobalTheory.FlagFix
open Formalism.QuantumDeterminants
end GlobalTheory.FlagFix


