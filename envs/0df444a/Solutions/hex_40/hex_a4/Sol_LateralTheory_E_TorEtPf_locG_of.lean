-- Prove2me | solution 1 for LateralTheory.E.TorEtPf.locG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:36.272259+00:00
-- url     : https://prove2.me/submissions/7eccd23b-07b8-4b5f-bfb3-cc6bc6c9abbb

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorEtPf
namespace LateralTheory.E.TorEtPf
theorem _root_.solution (h : ProjG) : LocG := by
  intro q _ S _ f g hfg ε hε
  letI := (torMap f g hε).toAlgebra
  letI := (pr2 f g hε).toAlgebra
  haveI := h q S f g hfg ε hε
  let e := IsLocalization.algEquiv (Submonoid.powers (algebraMap S (Tor f g hε) g))
    (Localization.Away (algebraMap S (Tor f g hε) g)) (ZMod q → Localization.Away g)
  refine ⟨AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun s => ?_)⟩
  have h1 : algebraMap S (Localization.Away (algebraMap S (Tor f g hε) g)) s =
      algebraMap (Tor f g hε) (Localization.Away (algebraMap S (Tor f g hε) g)) (torMap f g hε s) := rfl
  rw [AlgEquiv.coe_ringEquiv, h1, AlgEquiv.commutes]
  rfl
end LateralTheory.E.TorEtPf
