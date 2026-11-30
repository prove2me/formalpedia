-- Prove2me | solution 1 for GlobalTheory.NormSum.gam_eq_card_stabAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:07:00.620222+00:00
-- url     : https://prove2.me/submissions/aa54f939-656a-46c9-82d7-ec9ae5dea0b2

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
namespace GlobalTheory.NormSum
theorem _root_.solution (D : D7) {N : ℕ} (J : Subgroup (GA D N)) (g : GA D N) :
    gam D J g = Nat.card (Formalism.UG.stabAt (ratG D N) J g) :=
  Nat.card_congr
    { toFun := fun γ => ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
      invFun := fun γ => ⟨γ.1.1, γ.1.2, γ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end GlobalTheory.NormSum
