-- Prove2me | solution 1 for GlobalTheory.HatNF.TodaLift.qminor_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:43:08.205222+00:00
-- url     : https://prove2.me/submissions/3264a58e-b888-4419-9907-36a9d9db5a23

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Definitions.hex_13.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftOfSmoothComm
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_e5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CellMulExp
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_e3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperator
import Theorems.hex_f6.hex_4a.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_left
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a1.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBF_SesqCls_sum_left
import Theorems.hex_80.hex_05.Thm_Formalism_FourierDecayAlt_P_PBF_SesqCls_zero_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TodaLift
open Matrix Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 GlobalTheory.HatNF.CellRules
noncomputable section
namespace GlobalTheory.HatNF.TodaLift
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {n t : ℕ} (E : Fin n → Fin n → A) (x : A)
    (a b : Fin t → Fin n) (u : ℂ) (h : ∀ i j : Fin t, Commute (E (a i) (b j)) x) : Commute (qminor E a b u) x := by
  have hT : ∀ (v : ℂ) (i j : Fin t), Commute (Tm E v (a i) (b j)) x := by
    intro v i j
    unfold Tm
    refine Commute.add_left ?_ (h i j)
    split_ifs
    · exact Algebra.commutes v x
    · exact Commute.zero_left x
  unfold qminor
  refine Commute.sum_left _ _ _ fun σ _ => ?_
  refine (Int.cast_commute _ x).mul_left (Commute.list_prod_left _ _ fun y hy => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  exact hT _ _ i
end GlobalTheory.HatNF.TodaLift
