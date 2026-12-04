-- Prove2me | solution 1 for P2M_GlobalTheory_PositivityModel_isBig_iff__8423c7ab405a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:47.983109+00:00
-- url     : https://prove2.me/submissions/82510666-12d2-4b67-8d82-1c66d03e7466

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_66.hex_e3.Thm_GlobalTheory_PositivityModel_isPsEff_iff
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_IsBig_of_cls_eq
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_IsNef_of_cls_eq
import Theorems.hex_53.hex_e4.Thm_GlobalTheory_IsPsEff_of_cls_eq
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_42.hex_70.Thm_GlobalTheory_ProjSpace_triv_nef_not_big
import Theorems.hex_77.hex_98.Thm_GlobalTheory_cls_triv
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
open ProjSpace
variable (k) (D : ℕ)
namespace GlobalTheory.PositivityModel
theorem _root_.solution (n : ℤ) : IsBig k (lbZPow (O1 k (D + 1)) n) ↔ 0 < n := by
  have hO := O1_isLB k (D + 1)
  have hA := isAmple_projective_O_one k (D + 1)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ((isPsEff_iff k D n).1 (h.isPsEff hA)).lt_of_ne ?_
    rintro rfl
    exact (triv_nef_not_big k D).2.2 (h.of_cls_eq (LB.isLB_triv _)
      (by rw [cls_lbZPow hO, cls_triv, zero_zsmul]))
  · lift n to ℕ using h.le
    exact ((isBig_twistingSheaf k (D + 1)).pow (algebraMap_top_eq k _) (isProjOver_str k _)
      (n := n) (by omega)).of_cls_eq (Twist.isLB_lbZPow hO _)
      rfl
end GlobalTheory.PositivityModel
