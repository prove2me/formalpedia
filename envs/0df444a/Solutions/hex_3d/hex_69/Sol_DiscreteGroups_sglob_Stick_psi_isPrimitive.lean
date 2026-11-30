-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.psi_isPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:49:20.419334+00:00
-- url     : https://prove2.me/submissions/d6c427ac-266b-42fe-8f49-49215fb916dd

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Theorems.hex_ab.hex_b0.Thm_DiscreteGroups_sglob_Stick_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [Algebra (ZMod p) k]
    {A : Type*} [CommRing A] [IsDomain A] (ζ : A) (hζ : IsPrimitiveRoot ζ p) :
    (psi p k ζ hζ.pow_eq_one).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod p) k 1
  refine AddChar.ne_one_iff.2 ⟨a, fun hf => ?_⟩
  rw [psi_apply, ha, ZMod.val_one, pow_one] at hf
  exact hζ.ne_one (Fact.out : p.Prime).one_lt hf
end DiscreteGroups.sglob.Stick
