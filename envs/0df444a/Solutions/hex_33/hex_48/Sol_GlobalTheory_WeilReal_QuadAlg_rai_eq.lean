-- Prove2me | solution 1 for GlobalTheory.WeilReal.QuadAlg.rai_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:41:10.069585+00:00
-- url     : https://prove2.me/submissions/65621126-b311-4cf3-962b-e56c0ab8d864

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
import Theorems.hex_1b.hex_7c.Thm_GlobalTheory_WeilReal_QuadAlg_sg_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {m n : ℕ}
variable {D : D7} (τ : D.what₂.Tau) {sS BS XS GS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT GT : Matrix (Fin m) (Fin m) ℂ}
  (pS pT : ℕ)
namespace GlobalTheory.WeilReal.QuadAlg
theorem _root_.solution (i : Fin m) (j : Fin n) (Q : MvPolynomial (FVar D m n) ℂ) :
    raiO τ (sgB pS) (sgB pT) i j Q = sgn (sgB pS j) • wOp (eV τ) (pp pS pT) (i, j) Q := by
  unfold raiO wOp
  by_cases h : pp pS pT (i, j)
  · rw [if_pos ((sg_iff pS pT i j).2 h), if_pos h]
    rfl
  · rw [if_neg (fun e => h ((sg_iff pS pT i j).1 e)), if_neg h]
    rfl
end GlobalTheory.WeilReal.QuadAlg
