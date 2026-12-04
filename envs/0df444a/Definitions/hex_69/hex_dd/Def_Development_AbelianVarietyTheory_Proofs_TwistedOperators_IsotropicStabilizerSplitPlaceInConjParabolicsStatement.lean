-- Prove2me | Definitions.hex_69.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolicsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolicsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T12:43:51.184339+00:00
-- url     : https://prove2.me/theorems/69dd07d7-398d-5814-b6f2-5574898c8064
-- title:
--   Isotropic Stabilizer Split Place In Conj Parabolics Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Stabilizer Split Place In Conj Parabolics Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicStabilizerSplitPlaceInConjParabolicsStatement.lean

import Mathlib
import Definitions.hex_72.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolics
import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar


