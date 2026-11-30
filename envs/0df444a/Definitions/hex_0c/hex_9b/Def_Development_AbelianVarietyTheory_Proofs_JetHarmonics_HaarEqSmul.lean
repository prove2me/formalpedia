-- Prove2me | Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:16:57.807271+00:00
-- url     : https://prove2.me/theorems/0c9bab03-6488-462d-8893-cbfd0837e527
-- title:
--   Haar Eq Smul
-- statement:
--   Definitions and structural lemmas for Haar Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HaarEqSmul.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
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
noncomputable section
namespace GlobalTheory.BesselDegree
open Formalism.FourierDecayAlt.P.HaarUniquenessConjugation
end GlobalTheory.BesselDegree


