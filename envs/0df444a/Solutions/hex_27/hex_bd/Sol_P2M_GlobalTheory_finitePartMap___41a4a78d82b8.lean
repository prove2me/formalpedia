-- Prove2me | solution 1 for P2M_GlobalTheory_finitePartMap___41a4a78d82b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:55.64514+00:00
-- url     : https://prove2.me/submissions/1cb9d343-5441-4e85-9c20-166c062aaed9

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_64.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGrpObjOfFlatClosed
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open IsLocalRing TensorProduct CategoryTheory Limits AlgebraicGeometry
universe u
variable {R : CommRingCat.{u}} [HenselianLocalRing R] {X Y Z : Scheme.{u}}
namespace GlobalTheory
theorem _root_.solution (g : Y ⟶ Spec R) (f : X ⟶ Spec R) [LocallyOfFiniteType f]
    [LocallyQuasiFinite f] (h : Y ⟶ X) (w : h ≫ f = g) :
    finitePartMap g f h w ≫ (finitePart f).ι = (finitePart g).ι ≫ h :=
  h.resLE_comp_ι _
end GlobalTheory
