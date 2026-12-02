-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOffUnit_proof_62d403db5b7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:17.042052+00:00
-- url     : https://prove2.me/submissions/8dc52e29-5406-46de-9c1c-268b82d6daf3

import Mathlib
import Definitions.hex_0b.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagOffPair
import Definitions.hex_fc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagForms
import Definitions.hex_b8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOffUnit
import Theorems.hex_e5.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_X_3253346bc4cf
import Theorems.hex_a9.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_mul_010d2e230716
import Theorems.hex_66.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_of_eq_4cde1a2b5f0a
import Theorems.hex_b9.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_pow_dbc197f278ca
import Theorems.hex_fe.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_sub_07568bbd02a8
import Theorems.hex_2d.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_lineVal_cross_520c123127dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalForms
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagOffUnit
theorem _root_.solution (hF : DiagOffFrame.Statement) (hM : DiagOffMinor.Statement) :
    DiagOffUnit.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hsec hgen hdet hx a ha W hW hrel hPW hΔ
  obtain ⟨i, l, k, k', hfr⟩ := hF Ω ι ν κ E Φ x B e φ δ hsec hgen hdet hx a ha W hW hrel hPW
  have hQ : lineMinor k k' ∉ W := fun hQ =>
    hΔ (hM Ω ι ν κ E Φ x B e φ δ hsec hgen hdet hx a ha W hW hrel hPW i l k k' hfr hQ)
  obtain ⟨hXi, hXl, N, F, hFd, hFv, hFW⟩ := hfr
  refine ⟨T.wwDeg (N + 3) 0, T.wwDeg N 1, F,
    (X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ N * X ⟨T.WBlk.det, l⟩ * lineMinor k k', hFd, ?_, ?_, hFW,
    ?_, ?_⟩
  · unfold lineMinor
    have := isMultiHomog_mul
      (isMultiHomog_mul (isMultiHomog_pow (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.base i) N)
        (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.det l))
      (isMultiHomog_sub
        (isMultiHomog_mul (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line0 k)
          (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line1 k'))
        (isMultiHomog_mul (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line0 k')
          (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line1 k)))
    refine isMultiHomog_of_eq this ?_
    funext b
    cases b <;> simp [T.wwDeg]
  · intro b
    cases b <;> simp [T.wwDeg]
  · intro hv
    rcases hW.mem_or_mem hv with h | h
    · rcases hW.mem_or_mem h with h | h
      · exact hXi (hW.mem_of_pow_mem _ h)
      · exact hXl h
    · exact hQ h
  · rw [hFv]
    simp only [lineMinor, map_mul, map_sub, map_pow, aeval_X]
    show algebraMap Ω Φ (x i) ^ N * algebraMap Ω Φ (δ l) * algebraMap Ω Φ (dualMinor e φ k k') * T.diagSec a =
      algebraMap Ω Φ (x i) ^ N * algebraMap Ω Φ (δ l) *
        (T.lineVal e (φ k) (a 0) * T.lineVal e (φ k') (a 1) - T.lineVal e (φ k') (a 0) * T.lineVal e (φ k) (a 1))
    rw [lineVal_cross, T.diagSec, dualMinor]
    ring
end DiagOffUnit
end GroundTheory.Heights₂.Heights.Inter
