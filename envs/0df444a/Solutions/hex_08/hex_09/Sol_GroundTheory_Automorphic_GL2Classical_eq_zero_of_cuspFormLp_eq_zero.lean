-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.eq_zero_of_cuspFormLp_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:09.823356+00:00
-- url     : https://prove2.me/submissions/718c888e-2267-4e65-8a95-5b893584639a

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_b9.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_centralSection_mul_mem_normOneGL
import Theorems.hex_1a.hex_cc.Thm_GroundTheory_Automorphic_GL2Classical_centralSection_of_mem_translateSpanCusp
import Theorems.hex_ba.hex_95.Thm_GroundTheory_Automorphic_RightCosetSpace_lintegral_eq_lintegral_automorphize
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
section Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
end Topology
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
variable (Γ)
variable {Γ}
variable (Γ)
section Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
section Measure
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
variable [LocallyCompactSpace G] [T2Space G]
end Measure
end Topology
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Topology Filter Set TopologicalSpace
open scoped ENNReal Pointwise Uniformity
namespace GroundTheory.Automorphic
noncomputable section
variable {G : Type*} [Group G]
namespace RightCosetSpace
variable (Γ : Subgroup G)
variable {Γ}
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
end RightCosetSpace
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
theorem cuspToL2_eq_zero_iff (φ : cuspForms K n) :
    cuspToL2 μ φ = 0 ↔ ∀ x ∈ Reduction.normOneGL K n, (φ : AdelicGLn.AdelicGL K n → ℂ) x = 0 := by
  constructor
  · intro h x hx
    have h1 : cuspQuot φ.2.1.isLeftInvariant =ᵐ[quotientMeasure Γ₁ μ] 0 := by
      refine (coeFn_cuspToL2 μ φ).symm.trans ?_
      rw [h]
      exact Lp.coeFn_zero _ _ _
    have h2 : (fun y : Reduction.normOneGL K n => (φ : AdelicGLn.AdelicGL K n → ℂ) y) =ᵐ[μ] 0 :=
      (quasiMeasurePreserving_mk Γ₁ μ).ae_eq h1
    have h3 := (Continuous.ae_eq_iff_eq μ (φ.2.1.continuous.comp continuous_subtype_val)
      continuous_const).1 h2
    exact congrFun h3 ⟨x, hx⟩
  · intro h
    refine Subtype.ext ?_
    rw [Submodule.coe_zero]
    refine Lp.ext ((coeFn_cuspToL2 μ φ).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
    refine Eventually.of_forall fun q => ?_
    obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
    exact h y y.2
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
theorem injOn_cuspToL2 :
    Set.InjOn (cuspToL2 μ) {φ : cuspForms K n | ∀ (s : {r : ℝ // 0 < r}) (x : AdelicGLn.AdelicGL K n),
      (φ : AdelicGLn.AdelicGL K n → ℂ) (Reduction.centralSection K n s * x) =
        (φ : AdelicGLn.AdelicGL K n → ℂ) x} := by
  intro φ hφ ψ hψ h
  have h0 : cuspToL2 μ (φ - ψ) = 0 := by
    rw [LinearMap.map_sub]
    exact sub_eq_zero.2 h
  rw [cuspToL2_eq_zero_iff] at h0
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨s, y, hy, rfl⟩ := exists_centralSection_mul_mem_normOneGL x
  rw [hφ s y, hψ s y, ← sub_eq_zero]
  exact h0 y hy
end CuspidalSpectrum
end
end GroundTheory.Automorphic
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (μ : Measure (Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure]
theorem solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    {v : cuspForms ℚ 2} (hv : v ∈ translateSpanCusp f) (h0 : cuspToL2 μ v = 0) : v = 0 := by
  exact injOn_cuspToL2 μ (fun s x => centralSection_of_mem_translateSpanCusp f hv s x)
    (fun _ _ => rfl) (h0.trans (map_zero _).symm)
