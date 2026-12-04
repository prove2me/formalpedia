-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_atTN_rank_3b71122ddd3b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:24.586279+00:00
-- url     : https://prove2.me/submissions/e8a682e8-0bbf-4ded-85f6-3922f84c56cf

import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_5c.hex_c4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColC
import Theorems.hex_e2.hex_cf.Thm_P2M_Formalism_BasicNotions_Examples__NZ_finrank_FK_eb17c25eb70a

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
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R) (K : ClsPkg)
variable (T : ℕ) [hT : Fact T.Prime]
variable (Dst : ℝ) (hD : 0 < Dst) (du : ℕ) (hdu : 0 < du) (Gam : ℝ) (hG : 1 < Gam)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Module.finrank ℂ (atTN hc K T Dst hD du hdu Gam hG).Mu0 = Fintype.card (K.cls 0) := by
  show Module.finrank ℂ (⊤ : Submodule ℂ (FK (K.cls 0))) = _
  rw [finrank_top, finrank_FK]
end Formalism.BasicNotions.Examples₂.NZ
