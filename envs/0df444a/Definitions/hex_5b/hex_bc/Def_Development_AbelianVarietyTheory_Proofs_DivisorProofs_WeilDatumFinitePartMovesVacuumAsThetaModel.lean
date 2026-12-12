-- Prove2me | Definitions.hex_5b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:33.888478+00:00
-- url     : https://prove2.me/theorems/5bbccf72-721f-56dd-91d1-556703c6829e
-- title:
--   Weil Datum Finite Part Moves Vacuum As Theta Model
-- statement:
--   Definitions and structural lemmas for Weil Datum Finite Part Moves Vacuum As Theta Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumFinitePartMovesVacuumAsThetaModel.lean

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsPairMass
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
import Definitions.hex_6e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedVacuumReads
import Definitions.hex_c3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartSurjective
import Definitions.hex_3e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralPointsFixAdelicClassicalVacuumStatement
import Definitions.hex_a7.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedVacuumConstantTrivialFinitePairsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacMoveFin
end GlobalTheory.VacMoveFin


