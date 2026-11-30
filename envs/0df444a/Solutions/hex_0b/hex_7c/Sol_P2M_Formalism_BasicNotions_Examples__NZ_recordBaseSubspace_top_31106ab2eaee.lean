-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:27:47.639351+00:00
-- url     : https://prove2.me/submissions/c661db13-b0b7-474e-989f-ac651dd297e0

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC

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
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} (D : Rows.Data R)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {μ} (he : D.eOp μ = LinearMap.id) : D.V0 μ = ⊤ := by
  unfold Rows.Data.V0; rw [he]; exact LinearMap.range_id
end Formalism.BasicNotions.Examples₂.NZ
