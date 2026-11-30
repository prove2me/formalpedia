-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.s_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:38.524772+00:00
-- url     : https://prove2.me/submissions/dd9c5eb2-ac18-493b-b7d3-4c5dd7769696

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
namespace TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m) :
    StrictMono D.s := by
  intro a b hab
  exact D.z_strict (D.alpha_strictMono hab)
end TwoFanData
end ColomboGeneralK2.Odd
