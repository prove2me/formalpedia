-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.Wt_eq_zero_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:20:38.297956+00:00
-- url     : https://prove2.me/submissions/529d1d6b-304e-4e82-a7bf-e1b6dbb564a8

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
import Theorems.hex_98.hex_4a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    (hl : hGL2.IsSmoothContinuous (πσ σ) l) {u : H} (hu : IsSm σ u) (h0 : ∀ t, Wt σ l u t = 0)
    (t : ℝ) : Wt σ l (dπ σ lH u) t = 0 := by
  have h1 := hasDerivAt_Wt hl hu t
  have e : Wt σ l u = fun _ => 0 := funext h0
  rw [e] at h1
  exact h1.unique (hasDerivAt_const t 0)
end GroundTheory.Automorphic.ArchWhittaker
