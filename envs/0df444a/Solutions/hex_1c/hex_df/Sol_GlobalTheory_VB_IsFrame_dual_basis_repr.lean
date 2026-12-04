-- Prove2me | solution 1 for GlobalTheory.VB.IsFrame.dual_basis_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:22:14.035756+00:00
-- url     : https://prove2.me/submissions/30c5dc3f-8596-4bdd-be40-2e1f8283bbfc

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
open GlobalTheory.VB.IsFrame
variable {e : ι → Γ(F, U)}
namespace GlobalTheory.VB.IsFrame
theorem _root_.solution (he : IsFrame e) (h : V ≤ U) (l : Γ(VB.dual F, V)) (i : ι) :
    (he.dual.basis h).repr l i = dualApp l le_rfl (resM F h (e i)) := by
  have h1 := he.dual.basis_equivFun_symm h ((he.dual.basis h).equivFun l)
  rw [LinearEquiv.symm_apply_apply] at h1
  conv_rhs => rw [h1]
  rw [dualApp_sum_smul_coord_eq, Module.Basis.equivFun_apply]
end GlobalTheory.VB.IsFrame
