-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_base_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:52:39.621473+00:00
-- url     : https://prove2.me/submissions/9ce8b528-5dca-49da-bfb9-12dd307a6338

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_92.hex_e6.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_fix_of_fix
import Theorems.hex_18.hex_2e.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_m0_mulVec_mem_orthogonal
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) {ν' : Fin (2 * r + k + 1) → ℂ} {m₀ : B.Mat k r}
    (hbase : D.IsBaseFrame S ν' m₀) :
    m₀ ∈ UH (Hpk k r) ∧ (∀ w, inWb k r w → inWb k r (m₀ *ᵥ w)) ∧
    m₀⁻¹ ∈ UH (Hpk k r) ∧ (∀ w, inWb k r w → inWb k r (m₀⁻¹ *ᵥ w)) ∧ IsUnit m₀.det ∧
    S.z = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ))⁻¹ • (m₀ *ᵥ S.z') ∧
    S.z' = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ)) • (m₀⁻¹ *ᵥ S.z) := by
  obtain ⟨hν, hνz, hνν, ⟨hmU, hmfix⟩, hmz⟩ := hbase
  have um := WeylGroupFacts.isUnit_of_uh hmU
  have hme : ∀ a : Fin r, m₀ *ᵥ Dx2.DF.ee k r a = Dx2.DF.ee k r a := fun a => (hmfix a a.isLt).1
  have hms : ∀ a : Fin r, m₀ *ᵥ Dx2.DF.es k r a = Dx2.DF.es k r a := fun a => (hmfix a a.isLt).2
  have hiU := WeylGroupFacts.uh_inv hmU
  have hie : ∀ a : Fin r, m₀⁻¹ *ᵥ Dx2.DF.ee k r a = Dx2.DF.ee k r a := fun a => vecw_fix_of_fix um (hme a)
  have his : ∀ a : Fin r, m₀⁻¹ *ᵥ Dx2.DF.es k r a = Dx2.DF.es k r a := fun a => vecw_fix_of_fix um (hms a)
  have hμ : ((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 (div_pos S.T'_pos S.T_pos)
    exact_mod_cast this.ne'
  have hz : S.z = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ))⁻¹ • (m₀ *ᵥ S.z') := by
    rw [hmz, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  refine ⟨hmU, fun w hw => Dx2.DF.m0_mulVec_mem_orthogonal m₀ hmU hme hms hw, hiU,
    fun w hw => Dx2.DF.m0_mulVec_mem_orthogonal m₀⁻¹ hiU hie his hw, um, hz, ?_⟩
  calc S.z' = m₀⁻¹ *ᵥ (m₀ *ᵥ S.z') := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ um, Matrix.one_mulVec]
    _ = m₀⁻¹ *ᵥ ((((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ)) • S.z) := by rw [hmz]
    _ = (((√(Tz k r S.z' / Tz k r S.z) : ℝ) : ℂ)) • (m₀⁻¹ *ᵥ S.z) := Matrix.mulVec_smul _ _ _
end Formalism.FourierDecayAlt.P.Topx1
