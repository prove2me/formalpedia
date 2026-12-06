-- Prove2me | Definitions.hex_5d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepMovedArchimedeanCoordsPolynomialHeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepMovedArchimedeanCoordsPolynomialHeightStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:15:05.953127+00:00
-- url     : https://prove2.me/theorems/5d705b16-3e87-506e-89be-59118b0bb251
-- title:
--   Weil Rep Moved Archimedean Coords Polynomial Height Statement
-- statement:
--   Definitions and structural lemmas for Weil Rep Moved Archimedean Coords Polynomial Height Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepMovedArchimedeanCoordsPolynomialHeightStatement.lean

import Mathlib
import Definitions.hex_94.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepMovedArchimedeanCoordsPolynomialHeight
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSmul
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
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay


