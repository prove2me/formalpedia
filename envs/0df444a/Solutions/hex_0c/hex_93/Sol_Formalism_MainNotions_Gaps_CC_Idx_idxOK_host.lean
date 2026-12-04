-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.idxOK_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:21:38.786279+00:00
-- url     : https://prove2.me/submissions/ca1815e5-9fe4-40a9-a433-b9ee9e308d19

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_98.hex_3e.Thm_Formalism_MainNotions_Gaps_CC_Idx_host_U_le
import Theorems.hex_aa.hex_bf.Thm_Formalism_MainNotions_Gaps_CC_Idx_host_relIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.CC.Idx
theorem _root_.solution (T : ℕ) (pz : 𝓞 H.E) (piG : Fin 2 → 𝓞 H.E) (h : LevHyp H T pz piG) :
    IdxOK (hostPar H T pz piG) R.f :=
  fun S => ⟨host_U_le H T pz piG h S, host_relIndex H T pz piG h S⟩
end Formalism.MainNotions.Gaps.CC.Idx
