-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.Gen.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:08:37.794819+00:00
-- url     : https://prove2.me/submissions/05a39770-f2c0-4990-8617-35a9429158a0

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
namespace Gen
theorem _root_.solution {D : Z.Opens} {S S' : Set (Fn Z)} (h : Gen D S)
    (hS : ∀ x ∈ S, ∃ b ∈ Subring.closure S', ∀ z ∈ D, x z = b z) : Gen D S' := by
  intro F hF
  obtain ⟨b, hb, e⟩ := h F hF
  suffices ∃ b' ∈ Subring.closure S', ∀ z ∈ D, b z = b' z by
    obtain ⟨b', hb', e'⟩ := this
    exact ⟨b', hb', fun z hz => (e z hz).trans (e' z hz)⟩
  clear e
  induction hb using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨0, zero_mem _, fun _ _ => rfl⟩
  | one => exact ⟨1, one_mem _, fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, e⟩ := hx
    obtain ⟨b, hb, e'⟩ := hy
    exact ⟨a + b, add_mem ha hb, fun z hz => congrArg₂ (· + ·) (e z hz) (e' z hz)⟩
  | neg x _ hx =>
    obtain ⟨a, ha, e⟩ := hx
    exact ⟨-a, neg_mem ha, fun z hz => congrArg (- ·) (e z hz)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, e⟩ := hx
    obtain ⟨b, hb, e'⟩ := hy
    exact ⟨a * b, mul_mem ha hb, fun z hz => congrArg₂ (· * ·) (e z hz) (e' z hz)⟩
end Gen
end GlobalTheory.AmpleLocal
