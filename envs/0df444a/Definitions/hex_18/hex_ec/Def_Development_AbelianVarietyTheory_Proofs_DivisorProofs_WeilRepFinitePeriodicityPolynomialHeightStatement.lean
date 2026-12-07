-- Prove2me | Definitions.hex_18.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:14.712247+00:00
-- url     : https://prove2.me/theorems/18ec0862-b10f-5b0a-ba55-13e60146bae6
-- title:
--   Weil Rep Finite Periodicity Polynomial Height Statement
-- statement:
--   Definitions and structural lemmas for Weil Rep Finite Periodicity Polynomial Height Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepFinitePeriodicityPolynomialHeightStatement.lean

import Mathlib
import Definitions.hex_9d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepFinitePeriodicityPolynomialHeight
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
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


