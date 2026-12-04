-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Q.comm_Tvprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:57:34.94376+00:00
-- url     : https://prove2.me/submissions/1a4c4059-9e28-4585-8406-253e74e0252b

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
import Theorems.hex_72.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_matrix_two_mem_sub
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Q
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Matrix Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)
namespace Formalism.FourierDecayAlt.P.MAx3.Q
theorem _root_.solution (z : A) (hpb : ∀ l, z * L.pb l = L.pb l * z) (hcb : ∀ l, z * L.cb l = L.cb l * z)
    (hcbi : ∀ l, z * L.cbi l = L.cbi l * z) (Y : ℂ) :
    z * L.Avr Y = L.Avr Y * z ∧ z * L.Bvr Y = L.Bvr Y * z := by
  have hS : ∀ l, L.Tvl Y l ∈ Formalism.FourierDecayAlt.P.MAx2.Jet.matSub (Subalgebra.centralizer ℂ {z}) (Fin 2) := by
    intro l
    refine Formalism.FourierDecayAlt.P.MAx2.Jet.matrix_two_mem_sub _ _ _ _ _ ?_ ?_ ?_ (Subalgebra.zero_mem _)
    · refine sub_mem (Subalgebra.algebraMap_mem _ _) ?_
      rw [Subalgebra.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.1 hw]; exact hpb l
    · refine neg_mem ?_
      rw [Subalgebra.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.1 hw]; exact hcb l
    · rw [Subalgebra.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.1 hw]; exact hcbi l
  have hT : L.Tvprod Y ∈ Formalism.FourierDecayAlt.P.MAx2.Jet.matSub (Subalgebra.centralizer ℂ {z}) (Fin 2) :=
    Subalgebra.list_prod_mem _ fun x hx => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx); exact hS l
  have h1 := (Subalgebra.mem_centralizer_iff _).1 (hT 0 0) z rfl
  have h2 := (Subalgebra.mem_centralizer_iff _).1 (hT 1 0) z rfl
  exact ⟨h1, h2⟩
end Formalism.FourierDecayAlt.P.MAx3.Q
