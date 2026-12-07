-- Prove2me | Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:45:15.499719+00:00
-- url     : https://prove2.me/theorems/c973bc97-023c-5534-8e4b-7a8d7148edc5
-- title:
--   Exists Levi Character Modulus Statement
-- statement:
--   Definitions and structural lemmas for Exists Levi Character Modulus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCharacterModulusStatement.lean

import Mathlib
import Definitions.hex_02.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulus
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


