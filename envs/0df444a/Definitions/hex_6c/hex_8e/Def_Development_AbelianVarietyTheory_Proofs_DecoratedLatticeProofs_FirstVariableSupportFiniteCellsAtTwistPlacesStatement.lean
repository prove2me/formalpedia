-- Prove2me | Definitions.hex_6c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstVariableSupportFiniteCellsAtTwistPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstVariableSupportFiniteCellsAtTwistPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:00:31.962409+00:00
-- url     : https://prove2.me/theorems/6c8e4546-4f70-5915-b5bf-e5ed8da2a090
-- title:
--   First Variable Support Finite Cells At Twist Places Statement
-- statement:
--   Definitions and structural lemmas for First Variable Support Finite Cells At Twist Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstVariableSupportFiniteCellsAtTwistPlacesStatement.lean

import Mathlib
import Definitions.hex_54.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstVariableSupportFiniteCellsAtTwistPlaces
import Definitions.hex_45.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocK
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


