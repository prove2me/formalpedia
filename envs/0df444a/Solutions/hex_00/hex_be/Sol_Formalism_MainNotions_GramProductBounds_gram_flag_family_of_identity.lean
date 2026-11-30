-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.gram_flag_family_of_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:12:31.624137+00:00
-- url     : https://prove2.me/submissions/0528f1bf-0c66-47d4-a803-33ac2d7083c3

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Theorems.hex_64.hex_6c.Thm_Formalism_MainNotions_GramProductBounds_gram_flag_of_identity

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
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution (hI : LatticeIdentityGeneric) {eps : ℝ} (Fm : FamP eps) (Cg cb Cu cT CT C0 A : ℝ) :
    FamilyGenericTermDetProductBound Fm Cg cb Cu cT CT C0 A :=
  ⟨3 + 2 * |CT|, fun _ hC => ⟨0, fun x _ i u u' => gram_flag_of_identity hI (Fm.D x i) (Fm.L x i) u u' hC⟩⟩
end Formalism.MainNotions.GramProductBounds
