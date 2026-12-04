-- Prove2me | solution 1 for GlobalTheory.PositivityModel.isNef_of_isPsEff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:22:11.97049+00:00
-- url     : https://prove2.me/submissions/366fa696-5a13-4d19-9449-5b693cf8ce1c

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_51.hex_33.Thm_GlobalTheory_PositivityModel_genericPoint_mem
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow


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
namespace GlobalTheory.PositivityModel
theorem _root_.solution [IsIntegral X] (hd : topologicalKrullDim X = 1) (h : IsPsEff N) :
    IsNef k N := by
  obtain ⟨A, hA, hs⟩ := h.2
  refine ⟨h.1, fun Z hZ => ?_⟩
  by_contra! hneg
  have key : ∀ m : ℕ, 1 ≤ m → 0 ≤ m * interNumRed k Z ![N] + interNumRed k Z ![A] := by
    intro m hm
    obtain ⟨r, hr, hs⟩ := hs m hm
    obtain ⟨s, hs⟩ := hasNonzeroSec_iff.1 hs
    have hT := isLB_tens (isLB_lbPow h.1 m) hA.isLB
    have h0 := (hZ.interNumRed_nonneg_of_sec hA (isLB_lbPow hT r) s (genericPoint_mem hd hZ) hs).1
    rw [hZ.interNumRed_lbPow hA hT, hZ.interNumRed_of_cls_eq_add hA hT (isLB_lbPow h.1 m) hA.isLB rfl,
      hZ.interNumRed_lbPow hA h.1] at h0
    exact nonneg_of_mul_nonneg_right h0 (Nat.cast_pos.2 hr)
  have hp := hA.interNumRed_pos hZ
  have := key ((interNumRed k Z ![A]).toNat + 1) (by omega)
  push_cast at this
  rw [Int.toNat_of_nonneg hp.le] at this
  nlinarith
end GlobalTheory.PositivityModel
