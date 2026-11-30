-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.g_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:00:47.749743+00:00
-- url     : https://prove2.me/submissions/8132c0cd-23bd-4390-be1b-51e107926723

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Theorems.hex_3d.hex_69.Thm_DiscreteGroups_sglob_Stick_psi_isPrimitive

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
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution : D.g 0 = -1 := by
  have hprim : D.ψ.IsPrimitive := psi_isPrimitive p k D.ζ D.prim
  have hne : D.ψ ≠ 1 := by
    have := hprim (a := 1) one_ne_zero
    rwa [AddChar.mulShift_one] at this
  unfold GSDatum.g
  rw [pow_zero, inv_one]
  exact gaussSum_one_left hne
end DiscreteGroups.sglob.Stick.GSDatum
