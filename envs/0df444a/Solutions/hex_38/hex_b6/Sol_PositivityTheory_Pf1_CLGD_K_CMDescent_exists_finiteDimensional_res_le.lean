-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.exists_finiteDimensional_res_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:46.081224+00:00
-- url     : https://prove2.me/submissions/4a06d535-8b13-4b1f-be40-a7eeac814917

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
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
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
theorem solution [FiniteDimensional F E] (M : IntermediateField F Ω) [FiniteDimensional F M]
    (hint : ∀ x : Ω, IsIntegral F x → IsIntegral E x) :
    ∃ M' : IntermediateField E Ω, FiniteDimensional E M' ∧
      ∀ σ ∈ M'.fixingSubgroup, res F σ ∈ M.fixingSubgroup := by
  classical
  let b := Module.finBasis F M
  let S : Set Ω := Set.range fun i ↦ ((b i : M) : Ω)
  have hSf : Finite S := Set.finite_range _ |>.to_subtype
  refine ⟨IntermediateField.adjoin E S, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact hint _ ((IsIntegral.of_finite F (b i)).map M.val)
  · intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro y hy
    have hb : ∀ i, res F σ ((b i : M) : Ω) = ((b i : M) : Ω) := fun i ↦
      hσ _ (IntermediateField.subset_adjoin E S ⟨i, rfl⟩)
    have key : ((res F σ).toLinearMap).comp M.val.toLinearMap = M.val.toLinearMap :=
      b.ext fun i ↦ by simpa using hb i
    have := LinearMap.congr_fun key ⟨y, hy⟩
    simpa using this
