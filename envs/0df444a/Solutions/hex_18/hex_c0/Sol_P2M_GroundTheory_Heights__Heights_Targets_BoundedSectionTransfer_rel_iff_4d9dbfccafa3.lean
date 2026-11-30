-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_rel_iff_4d9dbfccafa3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:59:29.460233+00:00
-- url     : https://prove2.me/submissions/cd574210-dd77-4de1-97a8-97a281c7d388

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Theorems.hex_49.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_isMultiHomog_sub_16bc8c65591c
import Theorems.hex_6c.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_eq_zero_iff_1aee2b1619c1
import Theorems.hex_61.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a
import Theorems.hex_41.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_sub_665f79e9bd9f
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
theorem _root_.solution {Ω Ω' : Type} [Field Ω] [Field Ω'] {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → Ω'}
    (hP : mCoordIdeal y' = mCoordIdeal y) {N D g h : MRing ι} {dN dD dg dh : K → ℕ}
    (hN : IsMultiHomog N dN) (hD : IsMultiHomog D dD) (hg : IsMultiHomog g dg) (hh : IsMultiHomog h dh)
    (hdeg : dg + dD = dN + dh) {s : Ω} {s' : Ω'} (hD0 : aeval y D ≠ 0) (hD0' : aeval y' D ≠ 0)
    (hs : aeval y N = s * aeval y D) (hs' : aeval y' N = s' * aeval y' D) :
    aeval y g = s * aeval y h ↔ aeval y' g = s' * aeval y' h := by
  classical
  have e : ∀ {Ω : Type} [Field Ω] (x : (Σ k, ι k) → Ω) (r : Ω), aeval x D ≠ 0 → aeval x N = r * aeval x D →
      (aeval x g = r * aeval x h ↔ aeval x (g * D - N * h) = 0) := by
    intro Ω _ x r hx hr
    rw [map_sub, map_mul, map_mul, hr, sub_eq_zero]
    exact ⟨fun h1 ↦ by rw [h1]; ring, fun h1 ↦ mul_right_cancel₀ hx (by rw [h1]; ring)⟩
  have hgD : IsMultiHomog (g * D - N * h) (dg + dD) :=
    isMultiHomog_sub (ArakelovGeometry.isMultiHomog_mul hg hD) (by rw [hdeg]; exact ArakelovGeometry.isMultiHomog_mul hN hh)
  rw [e y s hD0 hs, e y' s' hD0' hs', aeval_eq_zero_iff hP hgD]
end GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
