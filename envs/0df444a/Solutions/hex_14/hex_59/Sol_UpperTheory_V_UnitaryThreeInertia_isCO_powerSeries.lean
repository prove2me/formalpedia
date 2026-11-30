-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.isCO_powerSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:41:14.569291+00:00
-- url     : https://prove2.me/submissions/1f6b52b7-008d-48f8-a5fe-ca3886747c4b

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
import Theorems.hex_b7.hex_52.Thm_UpperTheory_V_UnitaryThreeInertia_isAdicComplete_of_pow_le
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution {n : ℕ} (hn : maximalIdeal R ^ n ≤ ⊥) : IsCO O (PowerSeries R) := by
  have hX : (maximalIdeal (PowerSeries R)) ^ n ≤ Ideal.span {PowerSeries.X} := by
    intro y hy
    have h1 : PowerSeries.constantCoeff y ∈ (maximalIdeal (PowerSeries R) ^ n).map (PowerSeries.constantCoeff (R := R)) :=
      Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_pow] at h1
    have h2 : (maximalIdeal (PowerSeries R)).map (PowerSeries.constantCoeff (R := R)) ≤ maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← PowerSeries.isUnit_iff_constantCoeff]
      exact (IsLocalRing.mem_maximalIdeal z).1 hz
    have h3 := hn (Ideal.pow_right_mono h2 n h1)
    rw [Ideal.mem_bot] at h3
    exact Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 h3)
  refine { complete := ?_, isLocalHom := ?_, res_surj := ?_ }
  · exact isAdicComplete_of_pow_le (K := Ideal.span {PowerSeries.X}) hX
      (IsLocalRing.le_maximalIdeal (by
        intro h
        have h1 : (1 : PowerSeries R) ∈ Ideal.span {PowerSeries.X} := by
          rw [h]
          exact Submodule.mem_top
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
        have := congrArg PowerSeries.constantCoeff hc
        simp at this))
  · haveI := IsCO.isLocalHom (O := O) (R := R)
    refine ⟨fun a ha => ?_⟩
    have h1 : IsUnit (algebraMap O R a) := by
      have := ha.map (PowerSeries.constantCoeff (R := R))
      rw [IsScalarTower.algebraMap_apply O R (PowerSeries R)] at this
      simpa using this
    exact isUnit_of_map_unit (algebraMap O R) a h1
  · intro y
    obtain ⟨a, ha⟩ := IsCO.res_surj (O := O) (PowerSeries.constantCoeff y)
    refine ⟨a, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
    intro hu
    apply ha
    convert hu using 1
    rw [map_sub, IsScalarTower.algebraMap_apply O R (PowerSeries R)]
    simp
end UpperTheory.V.UnitaryThreeInertia
