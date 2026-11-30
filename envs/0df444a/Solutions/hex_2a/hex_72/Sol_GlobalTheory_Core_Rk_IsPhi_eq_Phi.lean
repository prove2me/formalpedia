-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IsPhi.eq_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:08.608335+00:00
-- url     : https://prove2.me/submissions/9c81acfc-d3e4-4e74-a8a4-96b653540563

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_48.hex_1b.Thm_GlobalTheory_Core_Rk_isPhi_Phi
import Theorems.hex_c6.hex_a6.Thm_GlobalTheory_Core_Rk_isPhi_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
namespace IsPhi
theorem _root_.solution {Φ} (h : IsPhi D Am u Φ) : Φ = Phi D Am u :=
  isPhi_unique D Am u h (isPhi_Phi D Am u ⟨Φ, h⟩)
end IsPhi
end GlobalTheory.Core.Rk
