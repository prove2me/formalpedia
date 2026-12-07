-- Prove2me | Definitions.hex_3a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacNormNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacNormNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:57:06.30967+00:00
-- url     : https://prove2.me/theorems/3a64ffb7-a8cf-5fd6-903c-884be72c0b6c
-- title:
--   Vac Norm Ne Zero
-- statement:
--   Definitions and structural lemmas for Vac Norm Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacNormNeZero.lean

import Mathlib
import Definitions.hex_2d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModModT
import Definitions.hex_16.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBound
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum GlobalTheory.NormRatio
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacuumNorm
end GlobalTheory.VacuumNorm


