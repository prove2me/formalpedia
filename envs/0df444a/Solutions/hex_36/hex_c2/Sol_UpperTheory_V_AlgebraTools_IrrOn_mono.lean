-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.IrrOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:34:35.915693+00:00
-- url     : https://prove2.me/submissions/1ec74a09-587d-4eb0-8ad8-e4ae2e419e46

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
namespace UpperTheory.V.AlgebraTools
namespace IrrOn
theorem _root_.solution {ρ : Representation k G V} {H H' : Subgroup G} (h : IrrOn ρ H) (hle : H ≤ H') : IrrOn ρ H' :=
  fun W hW => h W fun g hg => hW g (hle hg)
end IrrOn
end UpperTheory.V.AlgebraTools
