-- Prove2me | solution 1 for GlobalTheory.VacUnique.apply_add_infRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:24:21.726971+00:00
-- url     : https://prove2.me/submissions/6f0a2108-3a84-4d46-a0ab-3184203f8fac

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDualStatement
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTop
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_b3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPointStatement
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefiniteStatement
import Definitions.hex_d6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationaStatement
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLatticeStatement
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotLinearIndependentStatement
import Definitions.hex_14.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalPointsFinitePartSelfDualLatticeIffStatement
import Definitions.hex_de.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinatesStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Theorems.hex_ab.hex_58.Thm_GlobalTheory_VacUnique_apply_real_add
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_ff.Thm_GlobalTheory_T_stdCharacter_halfSymplecticForm_realPoint
import Theorems.hex_89.hex_b4.Thm_GlobalTheory_T_symplecticAdelicForm_biadditive_alternating_rational
import Theorems.hex_6a.hex_f2.Thm_GlobalTheory_VacUnique_finRat_inf
import Theorems.hex_8f.hex_73.Thm_GlobalTheory_VacUnique_piW_ratW
import Theorems.hex_b9.hex_14.Thm_GlobalTheory_VacUnique_ratW_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
noncomputable section
open GlobalTheory GlobalTheory.VacUnique
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.VacUnique
theorem _root_.solution (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (v : Matrix (Fin T.rank) (Fin S.rank) D.host.E) {ε : ℂ} (he : heisO ψ S T (finRat S T (-v)) f = ε • f) (z : RW T S) :
    f (iotaW σ T S (z + infRat S T v)) =
      (ψ (-symplOH S T (ratW T S v) (finRat S T (-v))) * ε) *
        Complex.exp (-(Real.pi * Complex.I) * (-omO S T (infRat S T v) z : ℝ)) * f (iotaW σ T S z) := by
  have e : iotaW σ T S (z + infRat S T v) = ratW T S v + (iotaW σ T S z + finRat S T (-v)) := by
    rw [ratW_eq h, AddMonoidHom.map_add, AddMonoidHom.map_neg]
    abel
  have e2 : symplOH S T (ratW T S v) (iotaW σ T S z + finRat S T (-v)) =
      symplOH S T (ratW T S v) (iotaW σ T S z) + symplOH S T (ratW T S v) (finRat S T (-v)) := by
    unfold symplOH
    rw [(GlobalTheory.T.symplecticAdelicForm_biadditive_alternating_rational D S T).2.1, mul_add]
  rw [e, hf.quasi, apply_real_add h hψ (finRat_inf S T _) he, e2, neg_add, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv ψ (symplOH S T (ratW T S v) (iotaW σ T S z)),
    GlobalTheory.T.stdCharacter_halfSymplecticForm_realPoint D θ ψ h.inf hψ S T _ _ (Or.inr (h.real_iota T S z)), piW_ratW h.inf, h.pi_iota, ← Complex.exp_neg]
  push_cast
  ring_nf
end GlobalTheory.VacUnique
