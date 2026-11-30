-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.kodairaNeron_bound_of_pi_sq_dvd_a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:47.967536+00:00
-- url     : https://prove2.me/submissions/7a0ee5ee-6b1c-4961-be4d-f38a9d065b18

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Theorems.hex_8f.hex_60.Thm_GroundTheory_Arith_Abelian_notScalable_vc
import Theorems.hex_a2.hex_c8.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_pi_cube_a6
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_4d.hex_7f.Thm_GroundTheory_Arith_Abelian_KNBound_of_vc
import Theorems.hex_2d.hex_27.Thm_GroundTheory_Arith_Abelian_knBound_III
import Theorems.hex_48.hex_8b.Thm_GroundTheory_Arith_Abelian_knBound_IV
import Theorems.hex_b7.hex_98.Thm_GroundTheory_Arith_Abelian_vc_IV_step
import Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hΔ : W.Δ ≠ 0) (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) (h6 : π ^ 2 ∣ W.a₆) :
    KNBound K W 4 := by
  have d6 : π ∣ W.a₆ := (dvd_pow_self π two_ne_zero).trans h6
  by_cases h4' : π ^ 2 ∣ W.a₄
  · obtain ⟨A₃, hA₃⟩ := h3
    obtain ⟨A₆, hA₆⟩ := h6
    by_cases hex : ∃ x y Y : 𝒪, W.toAffine.Equation x y ∧ π ∣ x ∧ y = π * Y ∧ π ∣ 2 * Y + A₃
    · obtain ⟨x, y, Y, e, dx, hy, hD⟩ := hex
      obtain ⟨s1, s2, s3, s4, s6⟩ := vc_IV_step W hπ h1 h2 hA₃ h4' hA₆ e dx hy hD
      refine KNBound.of_vc K W ⟨1, 0, 0, y⟩ ?_
      obtain ⟨B₁, hB₁⟩ := s1
      obtain ⟨B₂, hB₂⟩ := s2
      obtain ⟨B₃, hB₃⟩ := s3
      obtain ⟨B₄, hB₄⟩ := s4
      obtain ⟨B₆, hB₆⟩ := s6
      exact kodairaNeron_bound_of_pi_cube_a6 K _ hπ (by rwa [vc_Δ_one]) (notScalable_vc hmin _) hB₁ hB₂ hB₃ hB₄ hB₆
    · push Not at hex
      exact (knBound_IV K W hπ h1 h2 hA₃ h4' hA₆ fun x y Y e dx hy hD =>
        hex x y Y e dx hy hD).mono K (by norm_num)
  · exact (knBound_III K W hπ h1 h2 h3 h4 d6 h4').mono K (by norm_num)
end GroundTheory.Arith.Abelian
