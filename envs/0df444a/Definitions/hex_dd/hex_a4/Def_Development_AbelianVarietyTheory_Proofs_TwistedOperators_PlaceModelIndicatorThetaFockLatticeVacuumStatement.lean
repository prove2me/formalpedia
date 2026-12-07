-- Prove2me | Definitions.hex_dd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelIndicatorThetaFockLatticeVacuumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelIndicatorThetaFockLatticeVacuumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:06.127547+00:00
-- url     : https://prove2.me/theorems/dda49c71-fdec-5033-8cfd-49afbd02f7a9
-- title:
--   Place Model Indicator Theta Fock Lattice Vacuum Statement
-- statement:
--   Definitions and structural lemmas for Place Model Indicator Theta Fock Lattice Vacuum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PlaceModelIndicatorThetaFockLatticeVacuumStatement.lean

import Mathlib
import Definitions.hex_99.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelIndicatorThetaFockLatticeVacuum
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


