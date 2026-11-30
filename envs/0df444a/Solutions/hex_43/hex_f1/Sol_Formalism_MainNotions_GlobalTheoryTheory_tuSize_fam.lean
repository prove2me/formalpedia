-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.tuSize_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:30:41.827921+00:00
-- url     : https://prove2.me/submissions/e7e7b72d-1a4b-4acc-82fa-55f7a6ffd3c6

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_79.hex_6a.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuSize_of
import Theorems.hex_00.hex_42.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_dataB_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C x0 : ℝ)
    (h : ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      StandardLattice.Conclusion5₂ (Fm.D x i) (Fm.L x i).sc (max 5 (Fm.CYL + 1)) C)
    (hC : C ≤ Fm.CTu) : TuSize Fm :=
  tuSize_of Fm (max 5 (Fm.CYL + 1)) C x0 h ⟨3, fun x h3 hx i => ⟨_, _, JDB.dataB_fam Fm x h3 hx i⟩⟩ hC
end Formalism.MainNotions.GlobalTheoryTheory
