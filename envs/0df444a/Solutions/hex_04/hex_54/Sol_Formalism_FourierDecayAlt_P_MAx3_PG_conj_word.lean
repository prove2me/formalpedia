-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.conj_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:14:04.276578+00:00
-- url     : https://prove2.me/submissions/69d948dc-e522-4fa0-b43c-8c0679cf66e6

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
import Theorems.hex_ac.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gs_mul_neg
import Theorems.hex_0a.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Gs_neg_mul
import Theorems.hex_cf.hex_dd.Thm_Formalism_FourierDecayAlt_P_MAx3_G_conj_hat
import Theorems.hex_4e.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_const
import Theorems.hex_6c.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_mono
import Theorems.hex_2a.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Ahat_poly
import Theorems.hex_83.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx3_G_raising_operator_polynomial
import Theorems.hex_e1.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_polyIn_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_02.hex_31.Thm_UpperTheory_Reformulated_B_Qk18_polyIn_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution : ∀ H : List (A P (DQ P)), (∀ h ∈ H, h ∈ plusHats L) →
    ∃ Hf : ℂ → List (A P (DQ P)), (∀ t, (Hf t).length = H.length) ∧ (∀ t, ∀ h ∈ Hf t, h ∈ plusHats L) ∧
      (∀ s : ℝ, Gs P (-s) * H.prod * Gs P s = (Hf s).prod) ∧ PolyIn (fun t => (Hf t).prod) (H.length * (P.r + 1))
  | [], _ => ⟨fun _ => [], fun _ => rfl, fun _ h hh => absurd hh List.not_mem_nil,
      fun s => by simp [Gs_neg_mul], by simpa using polyIn_const (1 : A P (DQ P))⟩
  | h :: H, hH => by
    obtain ⟨Hf, h1, h2, h3, h4⟩ := solution H (fun x hx => hH x (List.mem_cons_of_mem _ hx))
    have hh : h ∈ plusHats L := hH h List.mem_cons_self
    have key : ∃ hf : ℂ → A P (DQ P), (∀ t, hf t ∈ plusHats L) ∧ (∀ s : ℝ, Gs P (-s) * h * Gs P s = hf s) ∧
        PolyIn hf (P.r + 1) := by
      rcases hh with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨fun t => L.Ahat (y + t), fun t => Or.inl ⟨_, rfl⟩, fun s => (G.conj_hat hTT hL s y).1,
          polyIn_mono (Ahat_poly P L y) (Nat.le_succ _)⟩
      · exact ⟨fun t => L.R0 (y + t), fun t => Or.inr ⟨_, rfl⟩, fun s => (G.conj_hat hTT hL s y).2,
          raising_operator_polynomial P L y⟩
    obtain ⟨hf, k1, k2, k3⟩ := key
    refine ⟨fun t => hf t :: Hf t, fun t => by simp [h1], fun t x hx => ?_, fun s => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact k1 t
      · exact h2 t x hx
    · rw [List.prod_cons, List.prod_cons, ← k2 s, ← h3 s]
      have : Gs P s * Gs P (-s) = 1 := Gs_mul_neg P s
      calc Gs P (-s) * (h * H.prod) * Gs P s = Gs P (-s) * h * (Gs P s * Gs P (-s)) * H.prod * Gs P s := by
            rw [this, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    · have := polyIn_mul k3 h4
      rw [List.length_cons, show (H.length + 1) * (P.r + 1) = P.r + 1 + H.length * (P.r + 1) by ring]
      exact this
end Formalism.FourierDecayAlt.P.MAx3.PG
