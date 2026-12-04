-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_eMuN_coe_bcf22e505530
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:30:53.143884+00:00
-- url     : https://prove2.me/submissions/f186e74c-3c68-4df2-ba29-df03dc75770c

import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Definitions.hex_64.hex_bb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg) (T : ℕ) [hT : Fact T.Prime]
  (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (hT2 : T ≠ 2) (φ : MuN (K.cls 0)) :
    ((eMuN hc K T Dst hD du hdu Gam hG hT2 φ : (atTN hc K T Dst hD du hdu Gam hG).Mram) : FK (K.cls 0)) =
      eE (K.cls 0) φ := rfl
end Formalism.BasicNotions.Examples₂.NZ
