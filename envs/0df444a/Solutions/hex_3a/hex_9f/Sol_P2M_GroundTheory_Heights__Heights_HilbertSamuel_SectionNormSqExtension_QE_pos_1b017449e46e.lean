-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_QE_pos_1b017449e46e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:25:30.001892+00:00
-- url     : https://prove2.me/submissions/09c27521-df46-4203-b4db-9d7bcb80ce17

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Theorems.hex_07.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Nd_pos_75aaaa12f9cb
import Theorems.hex_83.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Qf_nonneg_86adb5b83e3d
import Theorems.hex_bc.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_G_ne_f9678be1ddd1
import Theorems.hex_af.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mem_mcPts_of_gens_8f6db9a5b082


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v)
    (he : ∀ c k, (e c k : ℤ) = d c k + m * A.a k) (hG : ∀ c j, IsMultiHomog (G c j) (e c))
    (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hFspan : mCoordIdeal y ≤ Ideal.span ((fun p => p.1) '' (F : Set (MRing ι × (K → ℕ)))))
    {x : (Σ k, ι k) → ℂ} (hx : x ∈ blockNZ ι) : 0 < Qf d G x + Ef A m F x := by
  have hQ := Qf_nonneg d G hx
  have hh : 0 < A.h x ^ (2 * m) := pow_pos (A.pos x hx) _
  have hE : 0 ≤ Ef A m F x :=
    mul_nonneg hh.le (Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Nd_pos _ hx).le)
  by_cases h0 : ∀ p ∈ F, ev p.1 x = 0
  · have hxm := mem_mcPts_of_gens hFspan hx h0
    obtain ⟨c, hc⟩ : ∃ c : ∀ k, ι k, ∀ k, x ⟨k, c k⟩ ≠ 0 := ⟨fun k => (hx k).choose, fun k => (hx k).choose_spec⟩
    have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => y_ne_zero hxm (hc k)
    obtain ⟨j, hj⟩ := exists_G_ne hgen hyc (he c) (hG c) (hGy c) hxm hc
    have hpos : 0 < Qf d G x := by
      refine Finset.sum_pos' (fun c' _ => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nd_pos _ hx).le)
        ⟨c, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => div_nonneg (sq_nonneg _) (Nd_pos _ hx).le)
          ⟨j, Finset.mem_univ _, div_pos (pow_pos (norm_pos_iff.mpr hj) 2) (Nd_pos _ hx)⟩⟩
    linarith
  · push Not at h0
    obtain ⟨p, hp, hpx⟩ := h0
    have hpos : 0 < Ef A m F x := mul_pos hh (Finset.sum_pos' (fun _ _ => div_nonneg (sq_nonneg _) (Nd_pos _ hx).le)
      ⟨p, hp, div_pos (pow_pos (norm_pos_iff.mpr hpx) 2) (Nd_pos _ hx)⟩)
    linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
