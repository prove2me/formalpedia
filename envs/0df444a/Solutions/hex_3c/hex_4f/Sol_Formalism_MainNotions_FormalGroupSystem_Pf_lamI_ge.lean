-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.lamI_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:35:51.479557+00:00
-- url     : https://prove2.me/submissions/3af14708-23bb-492a-aeca-ec483d54ee03

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : Std p n' k1 t m c r TT a b lam0 w) (s : Fin n') (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k1 + 1) :
    -w 1 s ≤ lamI lam0 s i := by
  unfold lamI
  rw [dif_pos ⟨h1, h2⟩]
  have hs := (h.w_low s).2
  have hd : lam0 s (Fin.last k1) ≤ lam0 s ⟨i - 1, by omega⟩ := h.dom s (by change i - 1 ≤ k1; omega)
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
