-- Prove2me | Definitions.hex_20.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepDerivativeLawOfL2Isometric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepDerivativeLawOfL2Isometric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:46:17.942179+00:00
-- url     : https://prove2.me/theorems/20e0a0fa-dcdd-5739-9bc5-c36fab514e8e
-- title:
--   Weil Rep Derivative Law Of L2 Isometric
-- statement:
--   Definitions and structural lemmas for Weil Rep Derivative Law Of L2 Isometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepDerivativeLawOfL2Isometric.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_a8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrArchPairAdeleJoin
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorArchimedeanMemAdelicSchwartzStatement
import Definitions.hex_9a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzHaarWeilStatement
import Definitions.hex_1b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicL2LimitZeroStatement
import Definitions.hex_14.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicL2EqZeroImpEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open MeasureTheory
namespace GlobalTheory.WeilL2Words
end GlobalTheory.WeilL2Words


