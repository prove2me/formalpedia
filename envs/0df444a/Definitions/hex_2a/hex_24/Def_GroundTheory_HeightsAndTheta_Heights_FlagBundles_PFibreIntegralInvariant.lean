-- Prove2me | Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:23:02.466599+00:00
-- url     : https://prove2.me/theorems/2a244d01-98d8-42bf-9fce-d4c593d3f4d8
-- title:
--   PFibre Integral Invariant
-- statement:
--   Definitions and structural lemmas for PFibre Integral Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_91.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sphereMeasure_univ_501d0f2b3793
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
namespace FibreIntegralInvariant
def sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) (n : Sphere2) : Sphere2 :=
  ⟨R n, by simp⟩
@[simp] theorem sphereMap_coe (R : E3 ≃ₗᵢ[ℝ] E3) (n : Sphere2) :
    (sphereMap R n : E3) = R n := rfl
theorem continuous_sphereMap (R : E3 ≃ₗᵢ[ℝ] E3) : Continuous (sphereMap R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _
def sphereHomeo (R : E3 ≃ₗᵢ[ℝ] E3) : Sphere2 ≃ₜ Sphere2 where
  toFun := sphereMap R
  invFun := sphereMap R.symm
  left_inv n := by ext1; simp
  right_inv n := by ext1; simp
  continuous_toFun := continuous_sphereMap R
  continuous_invFun := continuous_sphereMap R.symm
instance : IsProbabilityMeasure sphereMeasure := ⟨sphereMeasure_univ⟩
def coordC (r : Fin 2) (i : Fin 3) : C(Sphere2 × Sphere2, ℝ) :=
  ⟨fun p => ((if r = 0 then p.1 else p.2 : Sphere2) : E3) i,
    (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp
      (continuous_if_const _ (fun _ => continuous_fst) (fun _ => continuous_snd)))⟩
def fibreQ (k : ℕ) : MvPolynomial (Fin 3) (Sphere2 × Sphere2 → ℝ) :=
  aeval (fun r : Fin 2 => ∑ i : Fin 3,
      X i * C (fun p : Sphere2 × Sphere2 => ((if r = 0 then p.1 else p.2 : Sphere2) : E3) i))
    (gMixed k)
end FibreIntegralInvariant
end
end GroundTheory.Heights₂.Heights.FlagBundles


