-- Prove2me | Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowPartFormsAndNonzeroVectorsEveryPlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowPartFormsAndNonzeroVectorsEveryPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:39:54.607679+00:00
-- url     : https://prove2.me/theorems/273e2b3e-2441-5b44-bcb5-31568bae5f21
-- title:
--   Row Part Forms And Nonzero Vectors Every Place
-- statement:
--   Definitions and structural lemmas for Row Part Forms And Nonzero Vectors Every Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowPartFormsAndNonzeroVectorsEveryPlace.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseLevelRowOfNonzeroGoodRowsPartStatement
import Definitions.hex_64.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroRationalLiftMemBasePartStatement
import Definitions.hex_cc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelFramesHermitianNeZeroOffPlaceStatement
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
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.RowsLift
end GlobalTheory.RowsLift


