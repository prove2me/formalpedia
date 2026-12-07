-- Prove2me | Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntertwinerUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntertwinerUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:00:25.052379+00:00
-- url     : https://prove2.me/theorems/ef122372-cd24-538c-9ad7-8582f9566260
-- title:
--   Archimedean Intertwiner Unique
-- statement:
--   Definitions and structural lemmas for Archimedean Intertwiner Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanIntertwinerUnique.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzHadamardLemma
import Definitions.hex_72.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzEqZeroOfWrongSignGaussianRelation
import Definitions.hex_60.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationCharacterInvariantFormStatement
import Definitions.hex_00.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFormConstL2Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
noncomputable section
open scoped Classical
namespace GlobalTheory.ArchInvForm
end GlobalTheory.ArchInvForm


