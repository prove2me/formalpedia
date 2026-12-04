-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_comp_satakeTransform_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:39.060812+00:00
-- url     : https://prove2.me/submissions/ad1e4a37-7c1c-4726-94d0-0b54ad885f4b

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_b5.hex_56.Thm_GroundTheory_Automorphic_Spherical_exists_perm_of_evalAt_eq
import Theorems.hex_03.hex_e5.Thm_GroundTheory_Automorphic_Spherical_evalAt_comp_satakeTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z z' : Fin n → ℂˣ) :
    (evalAt z).comp (satakeTransform μ (F := F) (n := n)) = (evalAt z').comp (satakeTransform μ) ↔
      ∃ σ : Equiv.Perm (Fin n), z' = z ∘ σ := by
  constructor
  · intro hzz
    refine exists_perm_of_evalAt_eq fun p hp => ?_
    rw [← range_satakeTransform (μ := μ) (F := F)] at hp
    obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).1 hp
    exact AlgHom.congr_fun hzz h
  · rintro ⟨σ, rfl⟩
    exact AlgHom.ext fun h => (evalAt_comp_satakeTransform z σ h).symm
end GroundTheory.Automorphic.Spherical
