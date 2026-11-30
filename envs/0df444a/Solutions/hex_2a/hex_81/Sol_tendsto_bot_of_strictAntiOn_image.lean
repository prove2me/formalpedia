-- Prove2me | solution 1 for tendsto_bot_of_strictAntiOn_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:27:08.025863+00:00
-- url     : https://prove2.me/submissions/78b15782-8d3e-4ece-97dd-8b9c5fa712fd

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents

set_option autoImplicit true
open Set Filter Topology
theorem _root_.solution {p v q w : NNReal} (hpv : p < v)
    {f : NNReal → NNReal} (hm : StrictAntiOn f (Ioo p v))
    (himg : f '' Ioo p v = Ioo q w) :
    Tendsto f (𝓝[>] p) (𝓝 w) := by
  have hne : (Ioo p v).Nonempty := nonempty_Ioo.2 hpv
  have hqw : q < w := nonempty_Ioo.1 (himg ▸ hne.image f)
  have hbdd : BddAbove (f '' Ioo p v) := himg ▸ bddAbove_Ioo
  have h := AntitoneOn.tendsto_nhdsWithin_Ioo_right hne hm.antitoneOn hbdd
  rwa [himg, csSup_Ioo hqw] at h
