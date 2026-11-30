-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.epi_subfield_closure_range_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:47:00.604314+00:00
-- url     : https://prove2.me/submissions/82421e50-0cc6-4e49-a5c9-d885c7e85a3c

import Definitions.hex_d3.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpiRingHomFieldClosure
import Definitions.hex_c0.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SubfieldClosureEqTopOfEpi
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo
theorem _root_.solution : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F),
    (∀ (T : Type) [CommRing T] (g₁ g₂ : F →+* T), g₁.comp β = g₂.comp β → g₁ = g₂) →
    Subfield.closure (Set.range β) = ⊤  := by
  intro O F _ _ β h
  set K := Subfield.closure (Set.range β) with hK
  rw [eq_top_iff]
  intro x _
  by_contra hx
  let g1 : F →+* TensorProduct K F F := (Algebra.TensorProduct.includeLeft : F →ₐ[K] TensorProduct K F F).toRingHom
  let g2 : F →+* TensorProduct K F F := (Algebra.TensorProduct.includeRight : F →ₐ[K] TensorProduct K F F).toRingHom
  have e : g1.comp β = g2.comp β := by
    ext o
    have ho : β o ∈ K := Subfield.subset_closure ⟨o, rfl⟩
    have : β o = algebraMap K F ⟨β o, ho⟩ := rfl
    change (β o) ⊗ₜ[K] (1:F) = (1:F) ⊗ₜ[K] (β o)
    rw [this, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have hh := h (TensorProduct K F F) g1 g2 e
  have h2 : x ⊗ₜ[K] (1:F) = (1:F) ⊗ₜ[K] x := RingHom.congr_fun hh x
  have h1 : (1:F) ∉ Submodule.span K ({x} : Set F) := by
    intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc
    apply hx
    have : x = algebraMap K F c⁻¹ := by
      have : algebraMap K F c * x = 1 := by rw [← Algebra.smul_def]; exact hc
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right this
    rw [this]; exact (c⁻¹).2
  obtain ⟨φ, hφ1, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have hφx : φ x = 0 := by
    have : φ x ∈ Submodule.map φ (Submodule.span K {x}) := ⟨x, Submodule.mem_span_singleton_self x, rfl⟩
    rwa [hφ, Submodule.mem_bot] at this
  have := congrArg (fun t => TensorProduct.lid K F (TensorProduct.map φ LinearMap.id t)) h2
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, hφx, zero_smul] at this
  rcases smul_eq_zero.mp this.symm with h3 | h3
  · exact hφ1 h3
  · apply hx
    rw [h3]; exact K.zero_mem
