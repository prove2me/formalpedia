-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.excl_small_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:24:28.004726+00:00
-- url     : https://prove2.me/submissions/71b5f87d-d3be-4183-bfa8-25a3b785f62a

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8d.hex_9f.Thm_Formalism_MainNotions_AuxBlock8_Pf_fill_top_ge
import Theorems.hex_78.hex_a1.Thm_Formalism_MainNotions_AuxBlock8_Pf_top_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (a b : HH D → ℤ) (hW : InWin L a b) (p : ℕ) (hp : p.Prime)
    (hpX : L.sc.X' ≤ (p : ℝ)) (j : ℕ) (s : HH D) (hs : s ∈ D.host.TT) (e : ℕ) (hx : Excl D p s e) :
    (a s : ℝ) / (p : ℝ) ^ e ≤ fill X b j (partner D p s e) := by
  obtain ⟨he, s', hs', -, -, hpart, -⟩ := hx
  have hb : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ) := fun t ht => (hW t ht).2.2
  rw [hpart]
  exact le_trans (top_small a b hW p hp hpX s hs e he.pos) (fill_top_ge X b hb j s' hs')
end Formalism.MainNotions.AuxBlock8.Pf
