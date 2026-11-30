-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.scal_mem_LieN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:52.317629+00:00
-- url     : https://prove2.me/submissions/ff5f4895-8212-4d07-92c4-161c1bafe8dd

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_21.hex_04.Thm_Formalism_MainNotions_BridgeLemma_scal_xv_skew
import Theorems.hex_00.hex_bc.Thm_Formalism_MainNotions_BridgeLemma_scal_xv_val
import Theorems.hex_2b.hex_1e.Thm_Formalism_MainNotions_BridgeLemma_geo_X_X
import Theorems.hex_41.hex_8d.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_le_X
import Theorems.hex_41.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_mono
import Theorems.hex_ce.hex_19.Thm_Formalism_MainNotions_BridgeLemma_geo_e_mem_Xa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (i : Fin r) (v : S.V) (hv : ∀ x ∈ F.Xa (i.val + 1), S.hT v x = 0) :
    xv S (F.e i) v ∈ F.LieN := by
  have heX : F.e i ∈ F.X := Submodule.subset_span ⟨i, rfl⟩
  refine ⟨scal_xv_skew _ _, ?_, ?_⟩
  · intro a ha1 har x hx
    rw [scal_xv_val _ _ x (geo_X_X F _ _ heX (geo_Xa_le_X F _ hx))]
    by_cases h : a ≤ i.val + 1
    · rw [hv x (geo_Xa_mono F h hx), zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (geo_e_mem_Xa F i _ (by omega))
  · intro x hx
    rw [scal_xv_val _ _ x (hx _ heX)]
    exact Submodule.smul_mem _ _ heX
end Formalism.MainNotions.BridgeLemma
