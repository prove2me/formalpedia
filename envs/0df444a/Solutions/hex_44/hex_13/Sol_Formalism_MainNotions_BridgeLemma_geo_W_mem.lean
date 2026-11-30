-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_W_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:07.215698+00:00
-- url     : https://prove2.me/submissions/a02c2436-ae96-4168-afbc-c5f09942ffdc

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_ce.hex_19.Thm_Formalism_MainNotions_BridgeLemma_geo_e_mem_Xa
import Theorems.hex_52.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_geo_castLE_eq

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
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (A : Matrix (Fin j) (Fin j) E) (hA : StrictUp A) (a : Fin j) :
    ∑ b, A b a • F.fvec (Fin.castLE hj b) ∈ F.Xa a.val := by
  refine sum_mem fun b _ => ?_
  by_cases hba : a ≤ b
  · rw [hA b a hba, zero_smul]
    exact Submodule.zero_mem _
  · have hba' : b.val < a.val := Fin.lt_def.1 (not_le.1 hba)
    have hbr : b.val < r := by have := a.isLt; omega
    rw [geo_castLE_eq hj b hbr, geo_fvec_cast]
    exact Submodule.smul_mem _ _ (geo_e_mem_Xa F ⟨b.val, hbr⟩ a.val hba')
end Formalism.MainNotions.BridgeLemma
