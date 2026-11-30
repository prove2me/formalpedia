-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.agree_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:10.534043+00:00
-- url     : https://prove2.me/submissions/dab98e80-77d6-4d0d-827b-f5c2d75db4a8

import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
import Definitions.hex_a6.hex_7c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigB
import Theorems.hex_fb.hex_38.Thm_DiscreteGroups_sglob_LConv_isMirabolic_mul
import Theorems.hex_0c.hex_7a.Thm_DiscreteGroups_sglob_LConv_isMirabolic_corner
import Theorems.hex_cc.hex_f0.Thm_DiscreteGroups_sglob_LConv_agree_of_isP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}
variable {ψ : AddChar k Circle} {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  {π₁ : Representation ℂ (GL (Fin (m + 1)) k) V₁} {π₂ : Representation ℂ (GL (Fin (m + 1)) k) V₂}
  {l₁ : Module.Dual ℂ V₁} {l₂ : Module.Dual ℂ V₂}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (hl₁ : IsFunctional ψ π₁ l₁) (hl₂ : IsFunctional ψ π₂ l₂) {v₁ : V₁} {v₂ : V₂}
    (hX : ∀ g : GL (Fin m) k, l₁ (π₁ (corner g) v₁) = l₂ (π₂ (corner g) v₂)) {p : GL (Fin (m + 1)) k}
    (hp : IsP p) (g : GL (Fin m) k) : l₁ (π₁ (corner g) (π₁ p v₁)) = l₂ (π₂ (corner g) (π₂ p v₂)) := by
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  exact agree_of_isP hl₁ hl₂ hX (isMirabolic_mul (isMirabolic_corner g) hp)
end DiscreteGroups.sglob.LConv
