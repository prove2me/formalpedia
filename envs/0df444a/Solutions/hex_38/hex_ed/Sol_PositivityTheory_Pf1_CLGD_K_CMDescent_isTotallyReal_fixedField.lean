-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.isTotallyReal_fixedField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:10.591706+00:00
-- url     : https://prove2.me/submissions/84ad8c17-1914-4b9c-b1ab-7fe394c4f3fd

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_c4.hex_41.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_exists_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
open ComplexConjugate
theorem solution {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [IsTotallyReal F]
    (Hp : Subgroup (Ω ≃ₐ[F] Ω)) (hc : ∀ (c : Ω ≃ₐ[F] Ω) (j : Ω →+* ℂ), (∀ x, j (c x) = conj (j x)) → c ∈ Hp) :
    IsTotallyReal (IntermediateField.fixedField Hp) := by
  let K := IntermediateField.fixedField Hp
  constructor
  intro v
  let φ : K →+* ℂ := v.embedding
  let _ : Algebra K ℂ := φ.toAlgebra
  have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := F) K
  let j : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[K] ℂ).toRingHom
  have hjK : ∀ y : K, j (y : Ω) = φ y := fun y ↦ (IsAlgClosed.lift : Ω →ₐ[K] ℂ).commutes y
  have hjF : ∀ x : F, conj (j (algebraMap F Ω x)) = j (algebraMap F Ω x) := by
    intro x
    have hr := IsTotallyReal.isReal (InfinitePlace.mk (j.comp (algebraMap F Ω)))
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hr
    have := RingHom.congr_fun hr x
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  obtain ⟨c, hcj⟩ := exists_conj j hjF
  have hcH : c ∈ Hp := hc c j hcj
  rw [← v.mk_embedding, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext y
  rw [ComplexEmbedding.conjugate_coe_eq]
  show conj (φ y) = φ y
  rw [← hjK, ← hcj]
  congr 1
  exact (IntermediateField.mem_fixedField_iff _ _).1 y.2 c hcH
