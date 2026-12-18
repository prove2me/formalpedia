-- Prove2me | Definitions.hex_60.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsClassSetPresentationCoefficientMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowsClassSetPresentationCoefficientMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:05:14.48934+00:00
-- url     : https://prove2.me/theorems/606649be-5332-5b42-9722-338693e2907f
-- title:
--   Rows Class Set Presentation Coefficient Map
-- statement:
--   Definitions and structural lemmas for Rows Class Set Presentation Coefficient Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowsClassSetPresentationCoefficientMap.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_78.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientMapLevelCharacterEquivariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
namespace GlobalTheory
end GlobalTheory


