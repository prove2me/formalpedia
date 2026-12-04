-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppIdx.kind_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:12:34.458749+00:00
-- url     : https://prove2.me/submissions/ce6d0fe2-d2c5-4bc2-9ea6-f5820d6409c5

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}
namespace Formalism.L2.SG.Pf.KppIdx
theorem _root_.solution (hr : r = kk + 2 * s + 1) (j : Fin r) :
    (∃ a, j = xI hr a) ∨ (∃ i, j = wI hr i) ∨ j = zI hr ∨ ∃ a, j = yI hr a := by
  rcases lt_or_ge j.1 s with h | h
  · exact Or.inl ⟨⟨j.1, h⟩, Fin.ext rfl⟩
  rcases lt_or_ge j.1 (s + kk) with h' | h'
  · exact Or.inr (Or.inl ⟨⟨j.1 - s, by omega⟩, Fin.ext (by show j.1 = s + (j.1 - s); omega)⟩)
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by show j.1 = s + kk; omega))))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨j.1 - (s + kk + 1), by omega⟩,
      Fin.ext (by show j.1 = s + kk + 1 + (j.1 - (s + kk + 1)); omega)⟩))
end Formalism.L2.SG.Pf.KppIdx
