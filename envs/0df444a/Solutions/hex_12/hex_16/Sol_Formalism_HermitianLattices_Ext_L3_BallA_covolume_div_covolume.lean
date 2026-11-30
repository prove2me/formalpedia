-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.BallA.covolume_div_covolume
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:18:18.617352+00:00
-- url     : https://prove2.me/submissions/e0fc2b9e-df0c-4f66-bc24-8ba62f9b5ced

import Mathlib
import Definitions.hex_df.hex_95.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_DiscreteTopologyOfZsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Module ZSpan Filter Topology Pointwise Bornology
noncomputable section
namespace Formalism.HermitianLattices.Ext.L3.BallA
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure]
private theorem covolume_eq_addHaarScalarFactor_mul_covolume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ν ν' : Measure E) [ν.IsAddHaarMeasure] [ν'.IsAddHaarMeasure] :
    ZLattice.covolume Λ ν =
      (Measure.addHaarScalarFactor ν ν' : ℝ) * ZLattice.covolume Λ ν' := by
  have h := Measure.isAddLeftInvariant_eq_smul ν ν'
  let b := Module.Free.chooseBasis ℤ Λ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ ν (ZLattice.isAddFundamentalDomain b ν),
    ZLattice.covolume_eq_measure_fundamentalDomain Λ ν' (ZLattice.isAddFundamentalDomain b ν')]
  generalize Measure.addHaarScalarFactor ν ν' = c at h ⊢
  rw [h]
  exact measureReal_nnreal_smul_apply _
end Formalism.HermitianLattices.Ext.L3.BallA
end
end

set_option autoImplicit false
open MeasureTheory Module ZSpan Filter Topology Pointwise Bornology
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.BallA
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure]
set_option backward.isDefEq.respectTransparency.types false
namespace Formalism.HermitianLattices.Ext.L3.BallA
theorem _root_.solution (L₁ L₂ : Submodule ℤ E) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ μ / ZLattice.covolume L₂ μ =
      L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure E,
      ν = Measure.map (Module.finBasis ℝ E).equivFunL.symm volume := ⟨_, rfl⟩
  have : ν.IsAddHaarMeasure := hν ▸ inferInstance
  have he : MeasurePreserving (Module.finBasis ℝ E).equivFunL.symm volume ν := by
    rw [hν]
    exact (Module.finBasis ℝ E).equivFunL.symm.continuous.measurable.measurePreserving _
  have hc := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  rw [covolume_eq_addHaarScalarFactor_mul_covolume L₁ μ ν, covolume_eq_addHaarScalarFactor_mul_covolume L₂ μ ν,
    mul_div_mul_left _ _ (NNReal.coe_pos.mpr hc).ne', ← ZLattice.covolume_comap L₁ ν volume he,
    ← ZLattice.covolume_comap L₂ ν volume he,
    ZLattice.covolume_div_covolume_eq_relIndex _ _ (fun _ h' ↦ h h'),
    ZLattice.comap_toAddSubgroup, ZLattice.comap_toAddSubgroup, Nat.cast_inj,
    LinearEquiv.toAddMonoidHom_commutes, AddSubgroup.comap_equiv_eq_map_symm',
    AddSubgroup.comap_equiv_eq_map_symm',
    AddSubgroup.relIndex_map_map_of_injective _ _ (Module.finBasis ℝ E).equivFunL.injective]
end Formalism.HermitianLattices.Ext.L3.BallA
