-- Prove2me | Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexificationOfDefiniteGroupFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexificationOfDefiniteGroupFormsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:01:29.951191+00:00
-- url     : https://prove2.me/theorems/ae4b1108-9b00-5f2d-985c-81e3b32c7dcf
-- title:
--   Exists Complexification Of Definite Group Forms Statement
-- statement:
--   Definitions and structural lemmas for Exists Complexification Of Definite Group Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsComplexificationOfDefiniteGroupFormsStatement.lean

import Mathlib
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexificationOfDefiniteGroupForms
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw


