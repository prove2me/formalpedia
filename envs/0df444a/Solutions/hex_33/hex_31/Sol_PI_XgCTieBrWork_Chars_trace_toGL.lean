-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.trace_toGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:00:02.818856+00:00
-- url     : https://prove2.me/submissions/f59a132b-b902-453b-8613-ee5ab0c622d3

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Theorems.hex_4c.hex_ab.Thm_PI_XgCTieBrWork_Chars_char_eq_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
namespace PI.XgCTieBrWork.Chars
theorem _root_.solution {k : Type} [Field k] {n : ℕ} (ρ : Representation k G (Fin n → k)) (x : G) :
    Matrix.trace ((toGL ρ x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = ρ.character x := by
  rw [char_eq_trace]
  rfl
end PI.XgCTieBrWork.Chars
