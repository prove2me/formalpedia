-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:25:30.636985+00:00
-- url     : https://prove2.me/submissions/bd80e28d-2b7d-4ee9-afce-036e2a039930

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Theorems.hex_a9.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_term_c049610d6fcd
import Theorems.hex_33.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Rf_pos_1629178e5fdf
import Theorems.hex_2e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_IsFlat_add_a1665cea2ce6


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
theorem _root_.solution (hsm : IsSmoothHerm A) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Sf d G A m F) (blockNZ ι) := by
  have hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => A.h x ^ (2 * m)) (blockNZ ι) := hsm.pow _
  have hQ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Qf d G) (blockNZ ι) := by
    unfold Qf
    exact ContDiffOn.sum fun c _ => ContDiffOn.sum fun j _ => contDiffOn_term _ _
  have hR : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Rf d) (blockNZ ι) := by
    unfold Rf
    exact ContDiffOn.sum fun c _ => contDiffOn_term _ _
  have hE : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ef A m F) (blockNZ ι) := by
    unfold Ef
    exact hh.mul (ContDiffOn.sum fun p _ => contDiffOn_term _ _)
  unfold Sf
  exact (hQ.add hE).div (hR.mul hh) fun x hx => (mul_pos (Rf_pos d hx) (pow_pos (A.pos x hx) _)).ne'
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
