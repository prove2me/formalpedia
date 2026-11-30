-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_buDefQ_of_c155c2c89675
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:36.07613+00:00
-- url     : https://prove2.me/submissions/b66e61ef-66ad-4948-8339-99e6a821b08d

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Theorems.hex_ed.hex_ec.Thm_P2M_Formalism_BasicNotions_Examples__NZ_rQsp_top_09ada28b9124
import Theorems.hex_c6.hex_c4.Thm_Formalism_BasicNotions_Rows_Data_sec_iota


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
theorem _root_.solution (he : D.eOp D.mu0 = LinearMap.id) (hi : Function.Bijective (D.iota D.mu0))
    (h : ∀ u φ F, D.Bu u φ (D.iota D.mu0 F) = D.perCol u D.mu0 φ F) : Rows.BuDefQ D := by
  intro u φ x
  obtain ⟨F, rfl⟩ := hi.2 x
  rw [D.sec_iota _ F (by rw [rQsp_top D he hi.1]; trivial), h]
end Formalism.BasicNotions.Examples₂.NZ
