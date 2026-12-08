-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.growth_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:29:50.680587+00:00
-- url     : https://prove2.me/submissions/2db6e5db-2436-4ce3-8950-801eb1b9a09e

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_f3.hex_d2.Thm_PositivityTheory_Rg_BcB_CG_PAut_logSize_nonneg
import Theorems.hex_24.hex_b0.Thm_PositivityTheory_Rg_BcB_CG_PAut_logSize_mul_infGL
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (F : GA E a → ℂ) (C N L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ x, ‖F x‖ ≤ C * Real.exp (N * (logSize x + L))) (z : GA E a) :
    ∃ (C' : ℝ) (M : ℕ), ∀ y : GL (Fin a) (Cinf E), ‖F (z * infGL E a y)‖ ≤ C' * height y ^ M := by
  obtain ⟨D, hD⟩ := logSize_mul_infGL z
  set P : ℝ := 4 * Fintype.card (InfinitePlace E)
  refine ⟨max C 0 * Real.exp (max N 0 * (D + L)), ⌈max N 0 * P⌉₊, fun y => ?_⟩
  have h1 : 1 ≤ height y := one_le_height y
  have hs0 : 0 ≤ logSize (z * infGL E a y) + L := add_nonneg (logSize_nonneg _) hL
  have hs : logSize (z * infGL E a y) + L ≤ D + L + P * Real.log (height y) := by linarith [hD y]
  have he : Real.exp (max N 0 * (D + L + P * Real.log (height y))) =
      Real.exp (max N 0 * (D + L)) * height y ^ (max N 0 * P) := by
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    congr 1
    ring
  have hr : height y ^ (max N 0 * P) ≤ height y ^ ⌈max N 0 * P⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  calc ‖F (z * infGL E a y)‖ ≤ C * Real.exp (N * (logSize (z * infGL E a y) + L)) := hF _
    _ ≤ max C 0 * Real.exp (max N 0 * (D + L + P * Real.log (height y))) := by
        refine mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le (le_max_right _ _)
        refine Real.exp_le_exp.2 ?_
        calc N * (logSize (z * infGL E a y) + L) ≤ max N 0 * (logSize (z * infGL E a y) + L) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (le_max_right _ _)
    _ = max C 0 * (Real.exp (max N 0 * (D + L)) * height y ^ (max N 0 * P)) := by rw [he]
    _ ≤ max C 0 * (Real.exp (max N 0 * (D + L)) * height y ^ ⌈max N 0 * P⌉₊) := by
        gcongr
    _ = _ := by ring
end PositivityTheory.Rg.BcB.CG.PAut
