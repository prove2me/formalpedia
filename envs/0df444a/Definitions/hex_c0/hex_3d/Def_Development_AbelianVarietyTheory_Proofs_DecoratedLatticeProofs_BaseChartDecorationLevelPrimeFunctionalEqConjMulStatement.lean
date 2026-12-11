-- Prove2me | Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChartDecorationLevelPrimeFunctionalEqConjMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChartDecorationLevelPrimeFunctionalEqConjMulStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T06:03:09.954252+00:00
-- url     : https://prove2.me/theorems/c03d88e0-693a-5172-b142-c26a289ae904
-- title:
--   Base Chart Decoration Level Prime Functional Eq Conj Mul Statement
-- statement:
--   Definitions and structural lemmas for Base Chart Decoration Level Prime Functional Eq Conj Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BaseChartDecorationLevelPrimeFunctionalEqConjMulStatement.lean

import Mathlib
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseChartDecorationLevelPrimeFunctionalEqConjMul
import Mathlib
import Definitions.hex_37.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColCond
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PhiOneVal


