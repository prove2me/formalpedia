-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.Xw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:13:36.437334+00:00
-- url     : https://prove2.me/submissions/109b9a62-23a7-4a0f-862a-b779ff3497c0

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
import Theorems.hex_0d.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_one_act
import Theorems.hex_f5.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx3_F_good_of_cut
import Theorems.hex_f5.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx3_F_uw_prod
import Theorems.hex_a8.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_F_key_alg
import Theorems.hex_8e.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_apply_matrix_vector
import Theorems.hex_13.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cut_tail
import Theorems.hex_7f.hex_d7.Thm_Formalism_FourierDecayAlt_P_new_vector_letter_plus
import Theorems.hex_22.hex_3c.Thm_Formalism_YangianSpanCharacter_P_key_alg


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hL : IsModelLevel P (DQ P) L) (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
    (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
    (j : M.Ty P → SmQ P.r P.TT) :
    ∀ w : List ℝ, M.CutWord P l (wordP w) → ∀ i q,
      Xw P l L (ju P j) w q i = evQ P (actA P (gRw P (DQ P) L l w (ixOf P _ i).1) j (ixOf P _ i).2) q
  | [], _, i, q => by
    have hu : ∀ e'', uw (sites P (DQ P)) (wordP []) e'' = 1 := fun e'' => by
      rw [uw_prod P (DQ P) l hS [] ⟨List.nodup_nil, fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil⟩]
      rfl
    have hg : ∀ e : Ix (Fin ([] : List ℝ).length), gRw P (DQ P) L l [] e = 1 := by
      intro e
      unfold gRw
      simp only [hu, mul_one]
      refine (Finset.sum_eq_single_of_mem e (Finset.mem_univ e) ?_).trans (Matrix.one_apply_eq e)
      intro b _ hb
      exact absurd (funext fun k => Fin.elim0 k) hb
    rw [hg, MAx3.one_act]
    rfl
  | Y :: w, hcw, ⟨b, i⟩, q => by
    have hcw' := cut_tail Y w hcw
    have IH := solution hL hS hFr j w hcw'
    show wordModuleApply P (if b then g2 P l L w Y else g1 P L w Y) (Xw P l L (ju P j) w) q i = _
    rw [apply_matrix_vector P _ _ j _ IH]
    have hNL := Formalism.FourierDecayAlt.P.new_vector_letter_plus (A P (DQ P)) (Fin w.length) P.r L
      (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) ((hFr w hcw').ee_fn _)
    have hG := good_of_cut (Y :: w) hcw
    have hG' := good_of_cut w hcw'
    have hsum : ∀ (c : Fin 2) (G : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))),
        G = (abelian₂ L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) *ᵥ
          ![io (L.Ar ((Y : ℝ) : ℂ)), io (L.Br ((Y : ℝ) : ℂ))]) c →
        ∑ e', G (ixOf P w.length i).1 e' * gRw P (DQ P) L l w e' =
          gRw P (DQ P) L l (Y :: w) (Fin.snoc (α := fun _ => Fin 2) (ixOf P w.length i).1 c) := by
      rintro c G rfl
      exact key_alg hL hS Y w hG hG' c (ixOf P w.length i).1
    cases b
    · exact congrArg (fun X => evQ P (actA P X j (ixOf P w.length i).2) q) (hsum 0 _ (congrFun hNL 0).symm)
    · exact congrArg (fun X => evQ P (actA P X j (ixOf P w.length i).2) q) (hsum 1 _ (congrFun hNL 1).symm)
end Formalism.FourierDecayAlt.P.MAx3.F
