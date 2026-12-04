-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__not_cover_of_isEmpty_0f18153551c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:04.479004+00:00
-- url     : https://prove2.me/submissions/cc4ddd4f-b83c-4d65-8300-4c2946c4501b

import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_9c.hex_2d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NStageTrivialCharacterCoeffEq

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
open NumberField IsDedekindDomain Formalism.MainNotions.S
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (D : D7) (h : IsEmpty D.ntw.Tw) : ¬ NTw.TwCover D.ntw := by
  intro hT
  have h2 : Ideal.span {((2 : ℕ) : 𝓞 ↥D.LL0)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    exact top_primitive (K := ↥D.LL0) 2 one_lt_two (by rw [Ideal.span_singleton_eq_top.mpr hu])
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h2
  have hm : ((2 : ℕ) : 𝓞 ↥D.LL0) ∈ P := hle (Ideal.mem_span_singleton_self _)
  have hne : P ≠ ⊥ := by
    rintro rfl
    exact two_ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hm))
  obtain ⟨i, -⟩ := hT 2 Nat.prime_two ⟨P, hP.isPrime, hne⟩ hm
  exact h.false i
end Formalism.BasicNotions.Examples₂
