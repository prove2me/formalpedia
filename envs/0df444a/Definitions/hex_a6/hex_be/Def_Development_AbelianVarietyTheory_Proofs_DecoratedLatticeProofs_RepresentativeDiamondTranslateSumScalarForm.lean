-- Prove2me | Definitions.hex_a6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RepresentativeDiamondTranslateSumScalarForm
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RepresentativeDiamondTranslateSumScalarForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:28:14.039009+00:00
-- url     : https://prove2.me/theorems/a6be9fa4-0e31-5fa9-94f8-5745262f3cc7
-- title:
--   Representative Diamond Translate Sum Scalar Form
-- statement:
--   Definitions and structural lemmas for Representative Diamond Translate Sum Scalar Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RepresentativeDiamondTranslateSumScalarForm.lean

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_51.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsChartPointRightTranslateStabilizerSplitPlaStatement
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChOfDil
import Definitions.hex_fd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartScalarFormAdelicPointEqClassTransportStatement
import Definitions.hex_36.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorsOnCharts
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlMemGfC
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


