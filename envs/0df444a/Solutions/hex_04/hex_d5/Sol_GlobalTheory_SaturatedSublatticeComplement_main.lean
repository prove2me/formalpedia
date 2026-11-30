-- Prove2me | solution 1 for GlobalTheory.SaturatedSublatticeComplement.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:47.764294+00:00
-- url     : https://prove2.me/submissions/76692a98-8fca-443f-bd3b-ab9c133d1832

import Mathlib
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SaturatedHasComplement
import Theorems.hex_12.hex_7a.Thm_GlobalTheory_SaturatedSublatticeComplement_saturated_has_complement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SaturatedSublatticeComplement
universe u_1 u_2
open Module
namespace GlobalTheory.SaturatedSublatticeComplement
theorem _root_.solution : ∀ {R : Type u_1} {V : Type u_2} [inst : CommRing R] [IsDedekindDomain R]
    [inst_2 : AddCommGroup V] [inst_3 : Module R V] (N M : Submodule R V), N ≤ M →
    Submodule.FG M → (∀ (r : R) (y : V), r ≠ (0 : R) → y ∈ M → r • y ∈ N → y ∈ N) →
    ∃ (A : Submodule R V), A ⊓ N = ⊥ ∧ A ⊔ N = M :=
  fun N M h1 h2 h3 => saturated_has_complement N M h1 h2 h3
end GlobalTheory.SaturatedSublatticeComplement
