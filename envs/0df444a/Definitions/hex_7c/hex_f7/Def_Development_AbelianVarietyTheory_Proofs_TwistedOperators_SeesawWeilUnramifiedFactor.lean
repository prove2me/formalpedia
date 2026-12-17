-- Prove2me | Definitions.hex_7c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilUnramifiedFactor
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilUnramifiedFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:43:12.656706+00:00
-- url     : https://prove2.me/theorems/7cf7a60e-8c0e-5c6b-b4d6-e5d9c29debd0
-- title:
--   Seesaw Weil Unramified Factor
-- statement:
--   Definitions and structural lemmas for Seesaw Weil Unramified Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilUnramifiedFactor.lean

import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_0b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawFramesWeilEquivalenceStatement
import Definitions.hex_88.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockAlgebraicThetaVectorsStableFiniteAdelesLieStatement
import Definitions.hex_6a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanOneParamLineTransposeGramUnitarStatement
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealLieOperatorThetaQuotientLineStatement
import Definitions.hex_00.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilDoublingValueStatement
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaIdentityStatement
import Definitions.hex_bc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFactorStatement
import Definitions.hex_cb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaArchimedeanStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


