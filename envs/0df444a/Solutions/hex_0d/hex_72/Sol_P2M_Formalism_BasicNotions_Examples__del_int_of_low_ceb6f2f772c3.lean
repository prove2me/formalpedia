-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__del_int_of_low_ceb6f2f772c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:08:00.769491+00:00
-- url     : https://prove2.me/submissions/10d1e136-484c-437d-bed2-55e22011d1bb

import Definitions.hex_90.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwistRecordRowDimensionZero
import Definitions.hex_78.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_CodeRecordDiscriminantLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (u : D.what₂.Word) (l : Fin (D.R.k - 2)) (h : D.s.letter u l = true)
    (τ : D.what₂.Tau) : ∃ z : ℤ, D.s.Del = z := by
  have h1 := D.s.u_letter u τ l.1 l.2
  obtain ⟨a, ha⟩ := (D.hcW u τ).u_half ⟨l.1 + 1, by omega⟩
  obtain ⟨b, hb⟩ := (D.hcW u τ).v_int ⟨l.1, by omega⟩
  rw [ha, hb, show D.s.letter u ⟨l.1, l.2⟩ = true from h, if_pos rfl] at h1
  exact ⟨b - a - 1, by push_cast; linarith⟩
end Formalism.BasicNotions.Examples₂
