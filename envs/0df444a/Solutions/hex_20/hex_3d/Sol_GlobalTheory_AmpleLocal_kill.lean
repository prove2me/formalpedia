-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:44:03.614779+00:00
-- url     : https://prove2.me/submissions/efc452bb-aabb-4ff5-86e3-50764632667b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_d3.hex_43.Thm_P2M_GlobalTheory_AmpleLocal_germ_res__61d0a20b152e
import Theorems.hex_c1.hex_9d.Thm_GlobalTheory_AmpleLocal_IsLoc_eq_basicOpen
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
theorem _root_.solution {D W : Z.Opens} {w F : Fn Z} (hW : IsCompact (W : Set Z)) (h : IsLoc D W w) (hw : w ∈ Reg W)
    (hF : F ∈ Reg W) (h0 : ∀ z ∈ D, F z = 0) : ∃ n : ℕ, ∀ z ∈ W, w z ^ n * F z = 0 := by
  obtain ⟨a, ha⟩ := hw
  obtain ⟨x, hx⟩ := hF
  obtain rfl := h.eq_basicOpen ha
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Z hW x a
    (sec_ext fun z hz => (germ_res' (Z.basicOpen_le a) x z hz).trans (by rw [hx, h0 z hz, map_zero]))
  refine ⟨n, fun z hz => ?_⟩
  have e := congrArg (Z.presheaf.germ W z hz).hom hn
  rwa [map_mul, map_pow, map_zero, ha, hx] at e
end GlobalTheory.AmpleLocal
