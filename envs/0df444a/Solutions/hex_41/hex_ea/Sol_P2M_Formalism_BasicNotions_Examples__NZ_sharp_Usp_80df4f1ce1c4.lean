-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sharp_Usp_80df4f1ce1c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:27:40.228579+00:00
-- url     : https://prove2.me/submissions/d0c16a46-b753-42c9-bfb4-d257ca6e14e5

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Theorems.hex_5a.hex_2f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_iota_4aa61ebc40d8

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : (RowSide.sharp D).Usp μ = D.what₂.Usp μ := by
  unfold RowSide.Usp Rows.Data.Usp
  rw [sharp_iota]; rfl
end Formalism.BasicNotions.Examples₂.NZ
