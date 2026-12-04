-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.liftM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:29:01.321433+00:00
-- url     : https://prove2.me/submissions/51c22453-4016-4a71-8e39-518af3078a7e

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_56.hex_65.Thm_Formalism_IndefR_Fin_HCount_liftM_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution {l m n : Type*} [Fintype m] (M : Matrix l m L) (N : Matrix m n L) (hM : IntM O M) (hN : IntM O N) :
    (liftM O M hM * liftM O N hN).map O.subtype = M * N := by
  rw [Matrix.map_mul, liftM_map, liftM_map]
end Formalism.IndefR.Fin.HCount
