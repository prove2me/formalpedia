-- Prove2me | solution 1 for GlobalTheory.T.exists_basis_subset_of_saturated_submodule
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:39:06.441379+00:00
-- url     : https://prove2.me/submissions/9f789207-80d3-4f94-8700-786cd8c4a46e

import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_08.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmodule
import Definitions.hex_4e.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmoduleStatement
import Definitions.hex_14.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientLatticeByIsotropicSubmoduleStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (N : Submodule ℤ Λ), (∀ (v : Λ) (n : ℤ), n ≠ 0 → n • v ∈ N → v ∈ N) → ∃ (k n : ℕ) (b : Module.Basis (Fin n) ℤ Λ) (f : Fin k → Fin n), Function.Injective f ∧ Submodule.span ℤ (Set.range fun i => b (f i)) = N  := by
  intro Λ _ _ _ N hN
  classical
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm (Module.Free.chooseBasis ℤ Λ) N
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ Λ)
  refine ⟨n, Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ), snf.bM.reindex e, fun i => e (snf.f i), ?_, ?_⟩
  · intro i j h
    exact snf.f.injective (e.injective h)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hnz : snf.a i ≠ 0 := by
        intro h0
        have h1 := snf.snf i
        rw [h0, zero_smul] at h1
        exact snf.bN.ne_zero i (Subtype.ext h1)
      have hmem : snf.a i • snf.bM (snf.f i) ∈ N := by
        rw [← snf.snf i]
        exact (snf.bN i).2
      have h2 := hN _ (snf.a i) hnz hmem
      simpa using h2
    · intro x hx
      have hs := snf.bN.sum_repr ⟨x, hx⟩
      have hx2 : x = ∑ i, (snf.bN.repr ⟨x, hx⟩ i) • (snf.bN i : Λ) := by
        calc x = ((⟨x, hx⟩ : N) : Λ) := rfl
          _ = ((∑ i, (snf.bN.repr ⟨x, hx⟩ i) • snf.bN i : N) : Λ) := by rw [hs]
          _ = ∑ i, (snf.bN.repr ⟨x, hx⟩ i) • (snf.bN i : Λ) := by
            rw [Submodule.coe_sum]
            simp
      rw [hx2]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [snf.snf i, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp⟩)

