-- Prove2me | solution 1 for GlobalTheory.CharPair.SecondBlockS.pair_X_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:19.040717+00:00
-- url     : https://prove2.me/submissions/41b8dd36-c17a-43fd-b432-7088b27540ed

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_be.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowDerivationChainRule_DetDer
import Definitions.hex_8b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlock
import Theorems.hex_8b.hex_3d.Thm_P2M_GlobalTheory_CharPair_SecondBlockS_pair_symm__f47a5b0ca239
import Theorems.hex_01.hex_f2.Thm_GlobalTheory_DefLift_BilFischer_pair_mul_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.DefLift.BilFischer
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SecondBlockS
namespace GlobalTheory.CharPair.SecondBlockS
theorem _root_.solution {σ : Type} [Fintype σ] (f g : MvPolynomial σ ℂ) (u v : σ) :
    pair (X u * pderiv v f) g = pair f (X v * pderiv u g) := by
  rw [mul_comm, pair_mul_X, pair_symm', ← pair_mul_X, pair_symm', mul_comm]
end GlobalTheory.CharPair.SecondBlockS
