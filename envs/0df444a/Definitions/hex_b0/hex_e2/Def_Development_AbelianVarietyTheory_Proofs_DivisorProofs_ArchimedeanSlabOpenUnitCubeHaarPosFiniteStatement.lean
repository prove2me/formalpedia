-- Prove2me | Definitions.hex_b0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabOpenUnitCubeHaarPosFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabOpenUnitCubeHaarPosFiniteStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:57:40.226699+00:00
-- url     : https://prove2.me/theorems/b0e27d9f-4d0b-5997-8976-5c1bf95d6df5
-- title:
--   Archimedean Slab Open Unit Cube Haar Pos Finite Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Slab Open Unit Cube Haar Pos Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSlabOpenUnitCubeHaarPosFiniteStatement.lean

import Mathlib
import Definitions.hex_76.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSlabOpenUnitCubeHaarPosFinite
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_c9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMixedSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix ENNReal
open scoped Classical
open GlobalTheory.ArchDecay


