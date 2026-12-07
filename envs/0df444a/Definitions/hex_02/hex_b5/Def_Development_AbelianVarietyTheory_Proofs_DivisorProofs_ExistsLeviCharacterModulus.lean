-- Prove2me | Definitions.hex_02.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:40:17.795064+00:00
-- url     : https://prove2.me/theorems/02b58dd9-62ec-5639-9f25-ccef529bc788
-- title:
--   Exists Levi Character Modulus
-- statement:
--   Definitions and structural lemmas for Exists Levi Character Modulus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCharacterModulus.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCmStatement
import Definitions.hex_47.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValueStatement
import Definitions.hex_ae.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivialStatement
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
namespace GlobalTheory.ThK.LawSep
end GlobalTheory.ThK.LawSep


