-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.Xw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:31.099621+00:00
-- url     : https://prove2.me/submissions/49f8c492-83a8-486f-a05a-ea29921765af

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_b3.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_add
import Theorems.hex_2b.hex_24.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_zero
import Theorems.hex_8c.hex_6e.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_mul
import Theorems.hex_09.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx3_F_Xw_eq
import Theorems.hex_33.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_deM_spec
import Theorems.hex_5b.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_la_comm
import Theorems.hex_7a.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_apply_block_extend
import Theorems.hex_48.hex_72.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_apply_matrix_one
import Theorems.hex_8b.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Bm_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
variable {P l L} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (u : Qp P.r P.TT → M.Ty P → ℂ) (hu : ∀ π, (fun q => u q π) ∈ smSub P.r P.TT) :
    ∀ (w : List ℝ) (q : Qp P.r P.TT) (i : Iota P w.length),
      Xw P l L u w q i = wordModuleApply P (Bm P l L w) (monL P L u 0 w) q i
  | [], q, i => (apply_matrix_one (N := 0) P u (fun i => hu i) q i).symm
  | y :: w, q, bi => by
    have ih : Xw P l L u w = wordModuleApply P (Bm P l L w) (monL P L u 0 w) :=
      funext fun q => funext fun i => solution u hu w q i
    have hB := Bm_mem (l := l) hTT hL w
    show wordModuleApply P (if bi.1 then g2 P l L w y else g1 P L w y) (Xw P l L u w) q bi.2 =
      wordModuleApply P (ext2 P (Bm P l L w) 0 (deM P L (Bm P l L w) + (frW P l L w).ee (y : ℂ) * Bm P l L w)
        (Bm P l L w)) (monL P L u 0 (y :: w)) q bi
    rw [apply_block_extend, ih, ← G.apply_matrix_mul]
    have e0 : (fun q' i' => monL P L u 0 (y :: w) q' (false, i')) =
        wordModuleApply P (io (la L (y : ℂ))) (monL P L u 0 w) := by
      funext q' i'; show wordModuleApply P (io (if false then _ else _)) _ _ _ = _; simp
    have e1 : (fun q' i' => monL P L u 0 (y :: w) q' (true, i')) =
        wordModuleApply P (io (lb L (y : ℂ))) (monL P L u 0 w) := by
      funext q' i'; show wordModuleApply P (io (if true then _ else _)) _ _ _ = _; simp
    rw [e0, e1, ← G.apply_matrix_mul, ← G.apply_matrix_mul]
    rcases bi with ⟨b, i⟩
    cases b
    · simp only [Bool.false_eq_true, if_false, g1]
      rw [zero_mul, G.apply_matrix_zero, add_zero]
      show wordModuleApply P (io (la L (y : ℂ)) * Bm P l L w) _ q i = _
      rw [la_comm hTT hL hB]
    · simp only [if_true, g2]
      have hlb := (deM_spec hTT hL hB).2 (y : ℂ)
      have e : (io (L.Dbi * L.R0 (y : ℂ)) + (frW P l L w).ee (y : ℂ) * io (L.Di * L.Ahat (y : ℂ)) :
          SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) * Bm P l L w =
          (deM P L (Bm P l L w) + (frW P l L w).ee (y : ℂ) * Bm P l L w) * io (la L (y : ℂ)) +
            Bm P l L w * io (lb L (y : ℂ)) := by
        show (io (lb L (y : ℂ)) + (frW P l L w).ee (y : ℂ) * io (la L (y : ℂ))) * Bm P l L w = _
        rw [add_mul, hlb, mul_assoc, la_comm hTT hL hB, add_mul, ← mul_assoc]
        abel
      rw [e, G.apply_matrix_add]
end Formalism.FourierDecayAlt.P.MAx3.NF
