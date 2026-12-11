-- Prove2me | Definitions.hex_55.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeVectorAdjointRowIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeVectorAdjointRowIntegralStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T06:19:30.271964+00:00
-- url     : https://prove2.me/theorems/557da6b7-bf88-5620-abf5-5dc2141245de
-- title:
--   Lattice Vector Adjoint Row Integral Statement
-- statement:
--   Definitions and structural lemmas for Lattice Vector Adjoint Row Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeVectorAdjointRowIntegralStatement.lean

import Mathlib
import Definitions.hex_f4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeVectorAdjointRowIntegral
import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


