-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.qminor_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:02.367246+00:00
-- url     : https://prove2.me/submissions/deef5954-781d-414d-9336-0ff8cffe3375

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_1e.hex_e7.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eab_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution {n t : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a b : Fin t → Fin n) (u : ℂ) :
    qminorOp (EabH H) a b u (0 : Matrix (Fin n) (Fin n) ℂ → E) = 0 := by
  unfold qminorOp
  apply Finset.sum_eq_zero
  intro σ _
  have : ∀ L : List ((Matrix (Fin n) (Fin n) ℂ → E) → (Matrix (Fin n) (Fin n) ℂ → E)), (∀ T ∈ L, T 0 = 0) →
      L.foldr (fun T h => T h) 0 = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons T L ih =>
      simp only [List.foldr_cons]
      rw [ih (fun T' h => hL T' (List.mem_cons_of_mem _ h))]
      exact hL T (by simp)
  rw [this, smul_zero]
  intro T hT
  rw [List.mem_ofFn] at hT
  obtain ⟨i, rfl⟩ := hT
  unfold Formalism.QuantumDeterminants.Top
  funext g
  simp [eab_zero]
end Formalism.FourierDecayAlt.P.Dx1.LZ
