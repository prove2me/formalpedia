-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.isInvInvariant_of_isMulRightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:44.386319+00:00
-- url     : https://prove2.me/submissions/587df9b7-8627-4f60-88b2-e0e46ce34e6c

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_a7.hex_f6.Thm_GroundTheory_Automorphic_exists_compactOpenSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)]
    [BorelSpace (G ⧸ Z)] (ν : Measure (G ⧸ Z)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    ν.IsInvInvariant := by
  obtain ⟨K, hK⟩ := exists_compactOpenSubgroup (G := G)
  set K' : Subgroup (G ⧸ Z) := K.toSubgroup.map (QuotientGroup.mk' Z)
  have hK'set : (K' : Set (G ⧸ Z)) = QuotientGroup.mk '' (K : Set G) := by
    simp [K']
  have hK'o : IsOpen (K' : Set (G ⧸ Z)) := by
    rw [hK'set]
    exact QuotientGroup.isOpenMap_coe _ K.isOpen
  have hK'c : IsCompact (K' : Set (G ⧸ Z)) := by
    rw [hK'set]
    exact hK.image QuotientGroup.continuous_mk
  have hK0 : ν K' ≠ 0 := hK'o.measure_ne_zero ν ⟨1, K'.one_mem⟩
  have hKT : ν K' ≠ ⊤ := hK'c.measure_lt_top.ne
  have e := Measure.isMulLeftInvariant_eq_smul ν.inv ν
  have hc : Measure.haarScalarFactor ν.inv ν = 1 := by
    have h := congrArg (fun μ : Measure (G ⧸ Z) => μ K') e
    simp only [Measure.inv_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    have hKinv : (K' : Set (G ⧸ Z))⁻¹ = K' := by
      ext x
      simp
    rw [hKinv] at h
    have := (ENNReal.mul_eq_right hK0 hKT).1 h.symm
    exact_mod_cast this
  exact ⟨by rw [e, hc, one_smul]⟩
end GroundTheory.Automorphic.SchurOrthogonality
