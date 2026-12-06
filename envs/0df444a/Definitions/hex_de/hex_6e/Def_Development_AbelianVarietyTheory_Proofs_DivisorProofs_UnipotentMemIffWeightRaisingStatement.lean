-- Prove2me | Definitions.hex_de.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaisingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaisingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:10:29.007902+00:00
-- url     : https://prove2.me/theorems/de6eac17-8ecd-5e3c-bbfe-2184b9add114
-- title:
--   Unipotent Mem Iff Weight Raising Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Mem Iff Weight Raising Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaisingStatement.lean

import Mathlib
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact


