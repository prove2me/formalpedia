-- Prove2me | solution 1 for P2M_Formalism_MainNotions_S_Pv_HH_rhoF_pos__b211a993c708
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:37:24.044513+00:00
-- url     : https://prove2.me/submissions/c5cbfed2-8f85-461e-ab0f-ee532d7734c1

import Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
import Theorems.hex_cc.hex_91.Thm_Formalism_MainNotions_S_Pv_HH_qS_pos
import Theorems.hex_3f.hex_7a.Thm_Formalism_MainNotions_S_Pv_HH_qS_le_rhoF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution (a : Fin (D.R.rS + 1)) : 0 < rhoF D a :=
  lt_of_lt_of_le (qS_pos D) (qS_le_rhoF D a)
end Formalism.MainNotions.S.Pv.HH
