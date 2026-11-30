-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_X_2a62ab3d94ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:35.09773+00:00
-- url     : https://prove2.me/submissions/7d78fc9d-0faa-4494-a55b-8a7696dcb687

import Definitions.hex_27.hex_df.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PairsModuloNormFixedQuadruple
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Theorems.hex_ec.hex_84.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Xsp_eq_33b2aaaaadf9
import Theorems.hex_b2.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_N_flag_98b98f983a1b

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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
variable {T : E} (F : LFlag S r T)
variable {F} {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) : ∀ x ∈ Xsp F, n x ∈ Xsp F := by
  rw [c3eqv_Xsp_eq]
  exact c3eqv_N_flag hn r
end Formalism.MainNotions.BridgeLemma₂
