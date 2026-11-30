-- Prove2me | solution 1 for Formalism.L2.G.Cmp.locAt_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:09:37.392134+00:00
-- url     : https://prove2.me/submissions/08b32e11-06e9-46b8-b940-575df7b32053

import Definitions.hex_43.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_LatticeComparisonCompatible
import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Theorems.hex_3c.hex_dd.Thm_Formalism_L2_G_Cmp_reGL_mem_UJ
import Theorems.hex_a6.hex_27.Thm_Formalism_L2_G_Cmp_gramN_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (B : GL (Fin D.R.k) D.host.E) (i : (D.gat u w hg).comp) (γ : ((D.gat u w hg).lev i).Γ) :
    (locAt X u w hg B).gamI i γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) := by
  exact reGL_mem_UJ (rank_eq_first_level D.R) (sigD D : D.host.E →+* D.host.E) D.sp.gram0 _ (fun x y => gramN_zero D x y) _
    ((X.g u w hg).gamI i γ).2
end Formalism.L2.G.Cmp
