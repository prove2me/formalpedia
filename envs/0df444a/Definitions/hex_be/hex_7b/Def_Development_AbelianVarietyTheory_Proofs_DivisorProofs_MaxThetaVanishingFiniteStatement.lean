-- Prove2me | Definitions.hex_be.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFiniteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:25:30.601436+00:00
-- url     : https://prove2.me/theorems/be7bea3a-7062-5e04-a8d9-0d440af24ede
-- title:
--   Max Theta Vanishing Finite Statement
-- statement:
--   Definitions and structural lemmas for Max Theta Vanishing Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxThetaVanishingFiniteStatement.lean

import Mathlib
import Definitions.hex_52.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFinite
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct


