-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajGm.measurable_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:40.572273+00:00
-- url     : https://prove2.me/submissions/091775d9-4e6e-4a9d-b68f-aa1f77a9c5f4

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Theorems.hex_e0.hex_e1.Thm_GlobalTheory_CompanionTheory_MajGm_measurable_kern
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajGm
namespace GlobalTheory.CompanionTheory.MajGm
theorem _root_.solution (ε β : ℝ) (m : ℕ) : Measurable (gm ε β m) := by
  unfold gm
  have hk := measurable_kern ε β
  refine Measurable.ite ?_ ?_ (by fun_prop)
  · have h1 : MeasurableSet {h : M22 | ‖h 1 0‖ ≤ ‖h 0 0‖} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {h : M22 | h 0 0 ≠ 0} :=
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    exact h1.inter h2
  · refine Measurable.mul (by fun_prop) (hk.comp (by fun_prop))
end GlobalTheory.CompanionTheory.MajGm
