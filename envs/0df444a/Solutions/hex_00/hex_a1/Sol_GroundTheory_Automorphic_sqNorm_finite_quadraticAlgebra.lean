-- Prove2me | solution 1 for GroundTheory.Automorphic.sqNorm_finite_quadraticAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:03:42.186354+00:00
-- url     : https://prove2.me/submissions/ff6dc63a-8387-46eb-8b06-56b648110fc7

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Theorems.hex_ab.hex_2e.Thm_GroundTheory_Automorphic_sq_two_omega_sub
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_33.hex_75.Thm_GroundTheory_Automorphic_sqNorm_of_quadratic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
open NumberField.InfinitePlace.Completion
universe u
variable {K : Type u} [Field K] [NumberField K]
open scoped NumberField.LiesOver
open GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
variable {γ t : K} [Fact (∀ r : K, r ^ 2 ≠ -γ + t * r)]
namespace GroundTheory.Automorphic
theorem _root_.solution {d β : K} (hd0 : d ≠ 0) (hβ : β ≠ 0)
    (w : HeightOneSpectrum (𝓞 (QuadraticAlgebra K (-γ) t)))
    (hgood : SqNorm (algebraMap K ((below K w).adicCompletion K) d) (algebraMap K _ β) ∨
      ∀ r : (below K w).adicCompletion K, r ^ 2 ≠ algebraMap K _ (t ^ 2 - 4 * γ)) :
    SqNorm (algebraMap (QuadraticAlgebra K (-γ) t) (w.adicCompletion (QuadraticAlgebra K (-γ) t))
        (algebraMap K (QuadraticAlgebra K (-γ) t) d))
      (algebraMap (QuadraticAlgebra K (-γ) t) (w.adicCompletion (QuadraticAlgebra K (-γ) t))
        (algebraMap K (QuadraticAlgebra K (-γ) t) β)) := by
  set v := below K w
  set φ := completionMap v w
  have hφ : ∀ x : K, φ (algebraMap K (v.adicCompletion K) x) =
      algebraMap (QuadraticAlgebra K (-γ) t) (w.adicCompletion (QuadraticAlgebra K (-γ) t))
        (algebraMap K (QuadraticAlgebra K (-γ) t) x) := by
    intro x
    rw [completionMap_algebraMap, ← IsScalarTower.algebraMap_apply]
  rw [← hφ, ← hφ]
  rcases hgood with h | h
  · exact h.map φ
  · have : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K _).injective
    refine sqNorm_of_quadratic φ h (s := algebraMap (QuadraticAlgebra K (-γ) t) _
      ((2 : QuadraticAlgebra K (-γ) t) * QuadraticAlgebra.omega - algebraMap K _ t)) ?_
      ((map_ne_zero _).2 hd0) ((map_ne_zero _).2 hβ)
    rw [← map_pow, sq_two_omega_sub, hφ]
end GroundTheory.Automorphic
