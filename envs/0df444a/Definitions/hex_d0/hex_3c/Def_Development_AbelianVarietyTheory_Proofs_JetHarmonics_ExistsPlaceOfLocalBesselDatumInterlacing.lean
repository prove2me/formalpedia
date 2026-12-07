-- Prove2me | Definitions.hex_d0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceOfLocalBesselDatumInterlacing
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceOfLocalBesselDatumInterlacing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:46:16.105536+00:00
-- url     : https://prove2.me/theorems/d03c87b2-ff2c-5b66-b00f-37eada29c806
-- title:
--   Exists Place Of Local Bessel Datum Interlacing
-- statement:
--   Definitions and structural lemmas for Exists Place Of Local Bessel Datum Interlacing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPlaceOfLocalBesselDatumInterlacing.lean

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliParamMemIntAddHalf
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapParamOfIsHCTypeW
import Definitions.hex_e6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsType
import Definitions.hex_14.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PlExists
import Definitions.hex_10.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormalisedLocalBesselDatumStatement
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.QuantumDeterminants GlobalTheory.ThA
namespace GlobalTheory.PlaceOfLocalBesselType
noncomputable def ext {k : ℕ} (u : Fin k → ℝ) (i : ℕ) : ℝ := if h : i - 1 < k then u ⟨i - 1, h⟩ else 0
end GlobalTheory.PlaceOfLocalBesselType
namespace GlobalTheory
open PlaceOfLocalBesselType
end GlobalTheory


