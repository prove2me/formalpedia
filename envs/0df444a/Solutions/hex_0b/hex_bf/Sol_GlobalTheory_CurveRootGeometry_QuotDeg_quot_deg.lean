-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.QuotDeg.quot_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:00:40.232485+00:00
-- url     : https://prove2.me/submissions/a2613c06-bda7-46e8-a6c6-cc2fe94f5e29

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_08.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubDegsFreeModuleNonpos
import Theorems.hex_ee.hex_95.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_exists_deg_eq_add
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_subDegs_freeModule_nonpos
import Theorems.hex_53.hex_12.Thm_GlobalTheory_CurveRootGeometry_QuotDeg_epi_eigenMap
import Theorems.hex_48.hex_69.Thm_GlobalTheory_FiniteCohTwists_finiteCoh
import Theorems.hex_9f.hex_94.Thm_GlobalTheory_VB_IsCohSub_deg_mem
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_VB_IsProjCurve_deg_eq_sum_eigen
import Theorems.hex_0e.hex_2a.Thm_GlobalTheory_VB_IsProjCurve_deg_shortExact
import Theorems.hex_5f.hex_a3.Thm_GlobalTheory_VB_IsProjCurve_finiteCoh
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_VB_IsSplitBy_exists_eq
import Theorems.hex_e7.hex_4f.Thm_GlobalTheory_VB_IsSplitBy_isFiniteQC_eigen
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_VB_deg_freeModule
import Theorems.hex_5b.hex_ad.Thm_GlobalTheory_VB_deg_shortExact
import Theorems.hex_12.hex_1d.Thm_GlobalTheory_VB_subDegs_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.QuotDeg
open GlobalTheory.QCoh (IsFiniteQC)
namespace GlobalTheory.CurveRootGeometry.QuotDeg
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C], IsSmoothProjCurve k C →
  ∀ (O : Type) [CommRing O], Splits O k → ∀ (F F' : C.Modules) (g g' : ℕ), IsVB F g → IsVB F' g' →
  ∀ (ρ : O →+* End F) (ρ' : O →+* End F') (φ : F ⟶ F'), IsEquivariant ρ ρ' φ → Epi φ →
    (∃ r : ℕ, Nonempty (kernel φ ≅ GlobalTheory.QCoh.freeModule C (Fin r))) →
    (∀ σ : O →+* k, deg k (eigen ρ' (scal C σ)) = deg k (eigen ρ (scal C σ))) ∧
      ∀ d ∈ subDegs k F, ∃ d' ∈ subDegs k F', d ≤ d' := by
  intro k _ _ C _ _ hC O _ hS F F' g g' hF hF' ρ ρ' φ hφ _ ⟨r, ⟨eK⟩⟩
  classical
  have hP := hC.toIsProjCurve
  have := hP.isNoetherian
  have := hF.isFiniteQC
  have := hF'.isFiniteQC
  have hK : ∀ d ∈ subDegs k (kernel φ), d ≤ 0 := by
    rw [subDegs_congr eK]; exact subDegs_freeModule_nonpos hP r
  refine ⟨fun σ => ?_, fun d ⟨G, i, hi, e⟩ => ?_⟩
  · obtain ⟨κ, _, τ, hτ⟩ := hS
    obtain ⟨j₀, rfl⟩ := hτ.exists_eq σ
    have := hτ.isFiniteQC_eigen ρ
    have := hτ.isFiniteQC_eigen ρ'
    have := fun j => epi_eigenMap hτ hφ (φ := φ) j
    have hKj : ∀ j, IsFiniteQC (kernel (eigenMap (scal C (τ j)) hφ)) := fun j =>
      .of_mono (kernel.ι (eigenMap (scal C (τ j)) hφ))
    have e₁ : ∀ j, deg k (eigen ρ (scal C (τ j))) =
        deg k (kernel (eigenMap (scal C (τ j)) hφ)) + deg k (eigen ρ' (scal C (τ j))) := fun j =>
      hP.deg_shortExact (S := ShortComplex.mk _ _ (kernel.condition (eigenMap (scal C (τ j)) hφ)))
        (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance)
    have e₂ : ∀ j, deg k (kernel (eigenMap (scal C (τ j)) hφ)) ≤ 0 := fun j => by
      let m : kernel (eigenMap (scal C (τ j)) hφ) ⟶ kernel φ :=
        kernel.lift φ (kernel.ι _ ≫ eigenι ρ _) (by
          rw [Category.assoc, ← eigenMap_ι (scal C (τ j)) hφ, kernel.condition_assoc, zero_comp])
      have : Mono m := mono_of_mono_fac (kernel.lift_ι _ _ _)
      exact hK _ (IsCohSub.deg_mem (i := m) ⟨inferInstance, inferInstance⟩)
    have hKφ : IsFiniteQC (kernel φ) := .of_mono (kernel.ι φ)
    have e₃ : deg k F = deg k (kernel φ) + deg k F' :=
      hP.deg_shortExact (S := ShortComplex.mk _ _ (kernel.condition φ))
        (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) inferInstance inferInstance)
    have e₄ : deg k (kernel φ) = 0 := by
      rw [deg_congr k eK]; exact deg_freeModule (hP.finiteCoh _) (Fin r)
    have e₅ := (hP.deg_eq_sum_eigen hτ ρ).1
    have e₆ := (hP.deg_eq_sum_eigen hτ ρ').1
    have e₇ : ∑ j, deg k (kernel (eigenMap (scal C (τ j)) hφ)) = 0 := by
      have : ∑ j, deg k (eigen ρ (scal C (τ j))) =
          ∑ j, deg k (kernel (eigenMap (scal C (τ j)) hφ)) + ∑ j, deg k (eigen ρ' (scal C (τ j))) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => e₁ j
      omega
    have e₈ := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => e₂ j).1 e₇ j₀ (Finset.mem_univ _)
    rw [e₁ j₀, e₈, zero_add]
  · obtain ⟨a, ha, b, hb, e'⟩ := exists_deg_eq_add hP φ hi
    refine ⟨b, hb, ?_⟩
    have := hK a ha
    omega
end GlobalTheory.CurveRootGeometry.QuotDeg
