-- Prove2me | Definitions.hex_c5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T00:15:15.322007+00:00
-- url     : https://prove2.me/theorems/c54ca993-5d1b-56a2-9edc-9a8e8550b7d9
-- title:
--   Level Functional Eq Of Classes Related At Place
-- statement:
--   Definitions and structural lemmas for Level Functional Eq Of Classes Related At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelFunctionalEqOfClassesRelatedAtPlace.lean

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_4e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.HAt.FvOff
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end GlobalTheory.Mem.Col2.HAt.FvOff


