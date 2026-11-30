-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.unipotent_normal_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:10:02.88608+00:00
-- url     : https://prove2.me/submissions/8551a226-1049-493b-b8e2-f0b6f4e6aa1e

import Definitions.hex_d4.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFgFib
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_cb.hex_51.Thm_Formalism_QuantumDeterminants_unitary_weyl_normal_holds
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_0c.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_one_mem_UW
import Theorems.hex_a5.hex_78.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_integral_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {a u : B.Mat k r}
    (ha : a ∈ UWset k r z) (hu : u ∈ C2.N0set k r z) : a * u * a⁻¹ ∈ C2.N0set k r z := by
  have hN := (unitary_weyl_normal_holds k r z hz.1 a ha u hu.1).1
  have hF := Formalism.FourierDecayAlt.P.unipotent_map_frame k r z hz
  have h1N : (1 : B.Mat k r) ∈ Nset k r := ((PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz).one_mem).1
  have hS_a : a ∈ Sset k r z := ⟨a, ha, 1, h1N, (mul_one a).symm⟩
  have hS_u : u ∈ Sset k r z := ⟨1, one_mem_UW z, u, hu.1, (one_mul u).symm⟩
  have hS_c : a * u * a⁻¹ ∈ Sset k r z := ⟨1, one_mem_UW z, _, hN, (one_mul _).symm⟩
  have hua : IsUnit a.det := WeylGroupFacts.isUnit_of_uh ha.1
  have e : a * u * a⁻¹ * a = a * u := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hua, Matrix.mul_one]
  have h2 := (hF.1 _ hS_c).2.2 a hS_a
  have h3 := (hF.1 a hS_a).2.2 u hS_u
  refine ⟨hN, ?_⟩
  rw [e, h3, hF.2 a ha, hu.2] at h2
  simpa using h2.symm
end PI.UnitaryGroupMassFormula.DLm.Gram
