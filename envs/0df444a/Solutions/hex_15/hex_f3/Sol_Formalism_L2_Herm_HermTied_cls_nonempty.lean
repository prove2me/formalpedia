-- Prove2me | solution 1 for Formalism.L2.Herm.HermTied.cls_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:48:48.238966+00:00
-- url     : https://prove2.me/submissions/2bf7a0c6-1600-4205-a968-57b8a9b2451c

import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Definitions.hex_66.hex_a8.Def_Formalism_LocalToGlobal_HermitianColumns_CocycleZeroMemInvariants
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Theorems.hex_6d.hex_c2.Thm_Formalism_L2_Herm_ClassTie_nonempty
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Herm
namespace HermTied
theorem _root_.solution {D : D7} (H : HermTied D) (u : D.what₂.Word) (i : ℕ) (hm : i ≤ D.R.m) :
    Nonempty ((D.mem u).C.cls i) := by
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · obtain ⟨c, _⟩ := (H.lev0 u).y_bij.2 (Quotient.mk'' 1)
    exact ⟨c⟩
  · exact (H.cls u i h1 hm).nonempty
end HermTied
end Formalism.L2.Herm
