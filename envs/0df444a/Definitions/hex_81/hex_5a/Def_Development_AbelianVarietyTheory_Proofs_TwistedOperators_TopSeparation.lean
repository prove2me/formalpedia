-- Prove2me | Definitions.hex_81.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopSeparation
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopSeparation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T19:02:27.643827+00:00
-- url     : https://prove2.me/theorems/815a3f6f-3f98-58fc-8435-70fc95db6778
-- title:
--   Top Separation
-- statement:
--   Definitions and structural lemmas for Top Separation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TopSeparation.lean

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankConvergesColumn
import Definitions.hex_df.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslateSobolevSepContinuous
import Definitions.hex_19.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactMeetsBesselTopRationalOrbitsStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneAdditiveBoundedCompactStatement
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneSimultaneousRightTranslateStatement
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneRightTranslateUnipotentStatement
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbeddingStatement
import Definitions.hex_77.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AtRealPlaceMemUnipotentFlagAdelicStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Mi.SepPer (contLeft)
noncomputable section
namespace GlobalTheory.SepRows.SepProof
section
open Classical
end
end GlobalTheory.SepRows.SepProof
end


