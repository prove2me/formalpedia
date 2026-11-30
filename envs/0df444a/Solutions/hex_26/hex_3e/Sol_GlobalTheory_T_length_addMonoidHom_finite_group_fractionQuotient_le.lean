-- Prove2me | solution 1 for GlobalTheory.T.length_addMonoidHom_finite_group_fractionQuotient_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:07:42.991783+00:00
-- url     : https://prove2.me/submissions/bef0325f-7dce-4135-9254-5a50527626b7

import Mathlib
import Definitions.hex_10.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthAddMonoidHomFiniteGroupFractionQuotientLe
import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_c9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthAddMonoidHomFiniteGroupFractionQuotientLeStatement
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_HomLen_length_addMonoidHom_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] (M : Type) [AddCommGroup M] [Module O M] (eM : M ≃ₗ[O] KO O)
    (A : Type) [AddCommGroup A] [Finite A],
    Module.length O (A →+ M) ≤
      Module.length O (O ⧸ Ideal.span {(l : O)}) * (padicValNat l (Nat.card A) : ℕ∞) := by
  first | exact @GlobalTheory.HomLen.length_addMonoidHom_le | exact GlobalTheory.HomLen.length_addMonoidHom_le | (intros; apply GlobalTheory.HomLen.length_addMonoidHom_le <;> assumption)
end _root_.GlobalTheory.T
