-- Prove2me | Definitions.hex_fa.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleFrameAdjointIntegralIffDualLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleFrameAdjointIntegralIffDualLatticeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:49:55.281411+00:00
-- url     : https://prove2.me/theorems/fae03658-36e5-569a-b936-02828c1d3cbf
-- title:
--   Idele Frame Adjoint Integral Iff Dual Lattice Statement
-- statement:
--   Definitions and structural lemmas for Idele Frame Adjoint Integral Iff Dual Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdeleFrameAdjointIntegralIffDualLatticeStatement.lean

import Mathlib
import Definitions.hex_c6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleFrameAdjointIntegralIffDualLattice
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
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
open GlobalTheory.LiftLevel


