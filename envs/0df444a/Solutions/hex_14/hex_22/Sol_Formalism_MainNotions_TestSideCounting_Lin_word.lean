-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.Lin_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:17:26.650484+00:00
-- url     : https://prove2.me/submissions/465dbf43-add7-47df-8305-6aa1abdf0b36

import Definitions.hex_8e.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Theorems.hex_0b.hex_3d.Thm_Formalism_MainNotions_TestSideCounting_wspan_op
import Theorems.hex_bc.hex_99.Thm_Formalism_MainNotions_TestSideCounting_Lin_X
import Theorems.hex_9d.hex_65.Thm_Formalism_MainNotions_TestSideCounting_Lin_pderiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (N N' : Fin n' → Matrix (Fin k) (Fin k) R) (h : ∀ s, N s * N' s = 1)
    (f : MvPolynomial (Fin n' × Fin k) R) :
    ∀ l : List (Fin n' × (Fin k × Fin k)), Lin N (opWord l f) ∈ WSpan l (Lin N f) := by
  intro l
  induction l with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨s, a, b⟩ := y
    show Lin N (X (s, a) * pderiv (s, b) (opWord l f)) ∈ _
    rw [map_mul, Lin_X, Lin_pderiv N N' h, Finset.sum_mul]
    refine Submodule.sum_mem _ fun b' _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [mul_smul_comm, MvPolynomial.C_mul', smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (wspan_op l _ s (a, b) b' c ih))
end Formalism.MainNotions.TestSideCounting
