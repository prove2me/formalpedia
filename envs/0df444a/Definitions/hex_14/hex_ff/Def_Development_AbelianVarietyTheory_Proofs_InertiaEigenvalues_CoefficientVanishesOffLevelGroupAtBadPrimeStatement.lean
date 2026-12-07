-- Prove2me | Definitions.hex_14.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientVanishesOffLevelGroupAtBadPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientVanishesOffLevelGroupAtBadPrimeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:11:55.526531+00:00
-- url     : https://prove2.me/theorems/14ff3594-9ac0-5251-a9b7-6020efaa209a
-- title:
--   Coefficient Vanishes Off Level Group At Bad Prime Statement
-- statement:
--   Definitions and structural lemmas for Coefficient Vanishes Off Level Group At Bad Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoefficientVanishesOffLevelGroupAtBadPrimeStatement.lean

import Mathlib
import Definitions.hex_94.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientVanishesOffLevelGroupAtBadPrime
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift


