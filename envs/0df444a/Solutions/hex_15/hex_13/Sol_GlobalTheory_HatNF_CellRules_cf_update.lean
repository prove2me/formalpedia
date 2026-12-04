-- Prove2me | solution 1 for GlobalTheory.HatNF.CellRules.cf_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:34:00.061905+00:00
-- url     : https://prove2.me/submissions/5571f1cf-0c5e-479e-8b63-3075d995287e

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
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.CellRules
open Matrix Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {k r : ℕ}
variable {g : Mx k r}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.HatNF.CellRules
theorem _root_.solution (c : Fin r → ℂ) (a : Fin r) (v : ℂ) {p : Fin (2 * r + k + 1)} (h1 : p ≠ eI k r a)
    (h2 : p ≠ esI k r a) : PI.QnWCellW.cf k r (Function.update c a v) p = PI.QnWCellW.cf k r c p := by
  have h1' : p.val ≠ a.val := fun h => h1 (Fin.ext h)
  have h2' : p.val ≠ 2 * r + k - a.val := fun h => h2 (Fin.ext h)
  have hp := p.isLt
  have hN : ∀ j, j ≠ a.val → PI.QnWCellW.cN r (Function.update c a v) j = PI.QnWCellW.cN r c j := by
    intro j hj
    unfold PI.QnWCellW.cN
    split_ifs with h
    · rw [Function.update_of_ne (fun e => hj (congrArg Fin.val e))]
    · rfl
  unfold PI.QnWCellW.cf
  rw [hN _ h1', hN _ (by omega)]
end GlobalTheory.HatNF.CellRules
