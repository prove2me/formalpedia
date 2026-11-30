-- Prove2me | solution 1 for GlobalTheory.DefPt.kronFamily_mul_one_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:49:37.869636+00:00
-- url     : https://prove2.me/submissions/768f7c77-df05-4f55-b51d-a85c6ee06b45

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_4c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KroneckerProductFamilyMulOneDet
import Theorems.hex_b9.hex_58.Thm_GlobalTheory_DefPt_kronFamily_mul
import Theorems.hex_03.hex_51.Thm_GlobalTheory_DefPt_kronFamily_one
import Theorems.hex_88.hex_48.Thm_GlobalTheory_DefPt_kronFamily_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DefPt
open scoped Matrix
namespace GlobalTheory.DefPt
theorem _root_.solution :
    ∀ (T : Type) [Fintype T] [DecidableEq T] (J : T → Type) [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
      (R : Type) [CommRing R] (M M' : ∀ t, Matrix (J t) (J t) R),
      kron M * kron M' = kron (fun t => M t * M' t) ∧
      kron (fun t => (1 : Matrix (J t) (J t) R)) = 1 ∧
      (kron M).det = ∏ t, (M t).det ^ (∏ s ∈ Finset.univ.erase t, Fintype.card (J s)) :=
  fun _ _ _ _ _ _ _ _ M M' => ⟨kronFamily_mul M M', kronFamily_one, kronFamily_det M⟩
end GlobalTheory.DefPt
