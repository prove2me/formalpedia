-- Prove2me | solution 1 for GlobalTheory.SgInf.continuousOn_isomConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:50.548132+00:00
-- url     : https://prove2.me/submissions/9ca3a970-3600-4fdc-bac0-0f56f554db9b

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_a3.hex_98.Thm_GlobalTheory_SgInf_continuous_eucl
import Theorems.hex_32.hex_f9.Thm_GlobalTheory_SgInf_continuous_gramVec
import Theorems.hex_81.hex_40.Thm_GlobalTheory_SgInf_continuous_gramM
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf
open IsomBound FrameBound
variable {k r : ℕ}
namespace GlobalTheory.SgInf
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (C : Set (Mat k r))
    (hC : ∀ γ ∈ C, IsUnit (gramM k r z z' γ).det) : ContinuousOn (isomConst z z') C := by
  have hM : Continuous fun γ : Mat k r => ∑ i, eucl (gramVec k r z z' γ i) :=
    continuous_finsetSum _ fun i _ => continuous_eucl.comp (continuous_gramVec z z' i)
  have hN : ContinuousOn (fun γ : Mat k r => ∑ i, ∑ j, ‖(gramM k r z z' γ)⁻¹ i j‖) C := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ContinuousOn.norm ?_
    have e : ∀ γ ∈ C, (gramM k r z z' γ)⁻¹ i j =
        (gramM k r z z' γ).det⁻¹ * (gramM k r z z' γ).adjugate i j := fun γ _ => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl
    refine ContinuousOn.congr ?_ e
    refine ContinuousOn.mul (ContinuousOn.inv₀ ((continuous_gramM z z').matrix_det.continuousOn)
      fun γ hγ => (hC γ hγ).ne_zero) ?_
    exact ((continuous_gramM z z').matrix_adjugate.matrix_elem i j).continuousOn
  unfold isomConst
  exact (hN.mul hM.continuousOn).add ((continuousOn_const.add hN).mul
    (continuousOn_const.add (hN.mul (hM.pow 2).continuousOn)))
end GlobalTheory.SgInf
