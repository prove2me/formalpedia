-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.teichOnto_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:39:24.421078+00:00
-- url     : https://prove2.me/submissions/705d203b-7aaf-4fc3-8f1d-844e3e7e81a6

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Mathlib.NumberTheory.Padics.Hensel
import Definitions.hex_6b.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfTeichOnto
import Theorems.hex_30.hex_17.Thm_Formalism_MainNotions_N_Ln03_Pf_teichOnto_toZMod_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.MainNotions.N.Ln03 Polynomial
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) :
    ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (not_lt.mp fun h' => h ((teichOnto_toZMod_eq_zero_iff x).mpr h'))
end Formalism.MainNotions.N.Ln03.Pf
