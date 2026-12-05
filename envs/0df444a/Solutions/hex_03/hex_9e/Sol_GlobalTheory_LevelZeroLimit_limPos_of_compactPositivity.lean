-- Prove2me | solution 1 for GlobalTheory.LevelZeroLimit.limPos_of_compactPositivity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:32.401333+00:00
-- url     : https://prove2.me/submissions/bd71e7c4-9aa1-464b-a351-c426d7a6ba5e

import Mathlib
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_f6.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimET
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PosAtOfCptCoefOfThmPActualCpt
import Definitions.hex_aa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelFormCutoffTendstoBelow
import Definitions.hex_d0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LimPosOfLimEvTOfCompactPositivity
import Theorems.hex_f6.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_rr_eq_form
import Theorems.hex_47.hex_20.Thm_Formalism_FourierDecayAlt_P_slice_compact_support_coefficient
import Theorems.hex_11.hex_d9.Thm_GlobalTheory_WeightedFormPos_formPosCpt_of_xiExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants NumberField MeasureTheory Filter Topology
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LevelZeroLimit
noncomputable section
theorem solution (hΞ : B.XiExists) (hA : P5.ThmPActualCpt) {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
    [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : KB.CptCoef p.T.base F) (Y : Finset ℝ) (N : ℕ) : LimPos p F Y N := by
  intro w hw _
  have hh : D.IsLocPt ([] : C.LPt) 0 := ⟨by simp, rfl⟩
  rw [PBL.rr_eq_form p F 0 (Nat.zero_le _) w [] [] hh hh]
  have h := GlobalTheory.WeightedFormPos.formPosCpt_of_xiExists hΞ hA Wp Wq P p 0 (Nat.zero_le _) w hw.1 _
    (fun e => Formalism.FourierDecayAlt.P.slice_compact_support_coefficient Wp Wq P p F 0 (Nat.zero_le _) w [] hh hF e)
  simpa using (Complex.le_def.1 h).1
