-- Prove2me | solution 1 for GlobalTheory.JacLineFiltration.sizeMatrix_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:55.576059+00:00
-- url     : https://prove2.me/submissions/3482849f-41fb-4014-957a-5d3e12ce913f

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_b9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirstStatement
import Definitions.hex_b4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetPolynomialScalarEval
import Definitions.hex_88.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacter
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.JacLineFiltration
namespace GlobalTheory.JacLineFiltration
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m]
    (b : SizeMatrix (Two (Fin 1) m) (Two (Fin 1) m)) :
    (b.1 false false = 1 ∧ b.1 false true = 0 ∧ b.1 true false = 0 ∧ b.1 true true = Fintype.card m) ∨
    (b.1 false false = 0 ∧ b.1 false true = 1 ∧ b.1 true false = 1 ∧
      b.1 true true + 1 = Fintype.card m) := by
  obtain ⟨b, h1, h2⟩ := b
  have r0 : b false false + b false true = 1 := by
    have := h1 false; rw [Fintype.sum_bool] at this; rw [add_comm]; exact this.trans (Fintype.card_fin 1)
  have r1 : b true false + b true true = Fintype.card m := by
    have := h1 true; rw [Fintype.sum_bool] at this; rw [add_comm]; exact this
  have c0 : b false false + b true false = 1 := by
    have := h2 false; rw [Fintype.sum_bool] at this; rw [add_comm]; exact this.trans (Fintype.card_fin 1)
  have c1 : b false true + b true true = Fintype.card m := by
    have := h2 true; rw [Fintype.sum_bool] at this; rw [add_comm]; exact this
  change (b false false = 1 ∧ b false true = 0 ∧ b true false = 0 ∧ b true true = Fintype.card m) ∨
    (b false false = 0 ∧ b false true = 1 ∧ b true false = 1 ∧ b true true + 1 = Fintype.card m)
  omega
end GlobalTheory.JacLineFiltration
