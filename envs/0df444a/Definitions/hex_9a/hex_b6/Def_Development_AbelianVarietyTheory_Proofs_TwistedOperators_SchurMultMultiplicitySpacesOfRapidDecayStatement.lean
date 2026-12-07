-- Prove2me | Definitions.hex_9a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurMultMultiplicitySpacesOfRapidDecayStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurMultMultiplicitySpacesOfRapidDecayStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:11:15.371426+00:00
-- url     : https://prove2.me/theorems/9ab6bb79-51f2-56d2-8842-ad97ec898ac5
-- title:
--   Schur Mult Multiplicity Spaces Of Rapid Decay Statement
-- statement:
--   Definitions and structural lemmas for Schur Mult Multiplicity Spaces Of Rapid Decay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchurMultMultiplicitySpacesOfRapidDecayStatement.lean

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurMultMultiplicitySpacesOfRapidDecay
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


