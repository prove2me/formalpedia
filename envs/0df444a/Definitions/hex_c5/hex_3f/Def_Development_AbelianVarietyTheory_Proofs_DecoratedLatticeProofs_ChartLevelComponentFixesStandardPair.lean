-- Prove2me | Definitions.hex_c5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelComponentFixesStandardPair
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelComponentFixesStandardPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:16:21.798044+00:00
-- url     : https://prove2.me/theorems/c53ff581-1ee0-5341-8d98-d61a2a4f7e2c
-- title:
--   Chart Level Component Fixes Standard Pair
-- statement:
--   Definitions and structural lemmas for Chart Level Component Fixes Standard Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChartLevelComponentFixesStandardPair.lean

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_67.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlacesStatement
import Definitions.hex_11.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceMatrixEqOfAgreeWithFramedGLStatement
import Definitions.hex_8e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GeneratorMemSplitPrimeLevelPrimeMemPlaceStatement
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelColumnSubOneMemBaseLatticeStatement
import Definitions.hex_f9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointBaseLatticeCoordsIntegralLastInPrimeStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairFrameCoordinatesIntegralAndFunctionaStatement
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
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
end


