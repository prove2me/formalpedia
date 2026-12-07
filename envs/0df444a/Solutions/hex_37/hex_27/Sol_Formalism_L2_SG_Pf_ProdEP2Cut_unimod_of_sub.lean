-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Cut.unimod_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:58.188484+00:00
-- url     : https://prove2.me/submissions/9d14791b-dff8-42aa-a08a-2bfd8065bbfd

import Mathlib
import Definitions.hex_82.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ConjSecondFactor
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Theorems.hex_65.hex_66.Thm_Formalism_L2_SG_Pf_ProdEP2Core_idxRatio_conj_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.ProdEP2Cut
theorem _root_.solution {G : Type} [Group G] (A B' : Subgroup G) (s : G) (hAB' : A ≤ B') (hs : s ∈ B')
    (hf : A.relIndex B' ≠ 0) : IdxRatio A (cj s A) = 1 := by
  have h := idxRatio_conj_sub A A B' s le_rfl hAB' hs hf
  rw [h, Subgroup.relIndex_self, Nat.cast_one]
end Formalism.L2.SG.Pf.ProdEP2Cut
