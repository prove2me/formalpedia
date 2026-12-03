-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.integral_mul_sphericalWhittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:33.716708+00:00
-- url     : https://prove2.me/submissions/bc4db815-8897-4fe5-ba39-c04be9bc010a

import Mathlib
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Theorems.hex_4b.hex_a3.Thm_GroundTheory_Automorphic_Spherical_eigenSubalgebra_eq_top
import Theorems.hex_b3.hex_41.Thm_GroundTheory_Automorphic_Spherical_integral_centralHecke_mul_sphericalWhittaker
import Theorems.hex_7b.hex_e0.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul_sphericalWhittaker
import Theorems.hex_90.hex_92.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_right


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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ} (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1)
    (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) (z : Fin n → ℂˣ)
    (h : SphericalHecke μ (F := F) (n := n)) (g : GL (Fin n) F) :
    ∫ x, (h : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (g * x) ∂μ =
      evalAt z (satakeTransform μ h) * sphericalWhittaker ψ₀ z g := by
  have htop := eigenSubalgebra_eq_top (μ := μ) z
    (fun g k hk => sphericalWhittaker_mul_right hψ₀ z g hk)
    (fun r hr g => integral_minusculeHecke_mul_sphericalWhittaker hψ₀ hψ₁ z hr g)
    (fun g => integral_centralHecke_mul_sphericalWhittaker hψ₀ z g)
  have hmem : h ∈ eigenSubalgebra μ z (sphericalWhittaker ψ₀ z)
      (fun g k hk => sphericalWhittaker_mul_right hψ₀ z g hk) := by
    rw [htop]
    exact Algebra.mem_top
  exact hmem g
end GroundTheory.Automorphic.Spherical
