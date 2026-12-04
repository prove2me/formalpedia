-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sharp_RRset_f973c4fc3f68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:42:50.831095+00:00
-- url     : https://prove2.me/submissions/d33d2a7b-c60e-4b7e-876c-e8a16fd66b26

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_de.hex_f4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowE
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Theorems.hex_5a.hex_2f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_iota_4aa61ebc40d8
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sharp_LamSet_3d42e08c156b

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
theorem _root_.solution (μ) : (RowSide.sharp D).RRset μ = D.what₂.RRset μ := by
  unfold RowSide.RRset Rows.Data.RRset
  rw [sharp_iota, sharp_LamSet]; rfl
end Formalism.BasicNotions.Examples₂.NZ
