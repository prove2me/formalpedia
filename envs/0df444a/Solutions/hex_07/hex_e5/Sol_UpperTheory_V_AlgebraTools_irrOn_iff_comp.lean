-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.irrOn_iff_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:23.560168+00:00
-- url     : https://prove2.me/submissions/dca0026a-4806-4350-af93-4853873b6027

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
theorem _root_.solution (ρ : Representation k G V) (H : Subgroup G) :
    IrrOn ρ H ↔ IrrOn (ρ.comp H.subtype : Representation k H V) ⊤ :=
  ⟨fun h W hW => h W fun g hg => hW ⟨g, hg⟩ trivial, fun h W hW => h W fun g _ => hW g g.2⟩
end UpperTheory.V.AlgebraTools
