-- Prove2me | Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:35.603305+00:00
-- url     : https://prove2.me/theorems/78494993-6518-586e-b968-4e6cd2547e34
-- title:
--   Levi Unipotent Haar Modulus Statement
-- statement:
--   Definitions and structural lemmas for Levi Unipotent Haar Modulus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentHaarModulusStatement.lean

import Mathlib
import Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulus
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


