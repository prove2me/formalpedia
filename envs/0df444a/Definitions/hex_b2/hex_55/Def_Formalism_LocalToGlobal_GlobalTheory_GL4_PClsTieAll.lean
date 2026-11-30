-- Prove2me | Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:59.316127+00:00
-- url     : https://prove2.me/theorems/b255d5d6-21f1-5a2f-a276-41786ce58dde
-- title:
--   PCls Tie All
-- statement:
--   Definitions and structural lemmas for PCls Tie All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieAll.lean

import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def FramesP {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) : Prop :=
  ∃ e : (D.fm u).clsP → Fin (D.R.N D.R.m - 1) → D.sp.X'.V,
    (∀ c a, e c a ∈ Formalism.MainNotions.flipTwoThree.dualSub D.sp.X' ((X.atT u).lattice₂ c)) ∧
    ∀ c c', Formalism.MainNotions.flipTwoThree.SameCls D.sp.X' (Formalism.MainNotions.flipTwoThree.Tu D u * D.host.g 0 * D.host.g 1) ((X.atT u).lattice₂ c)
      ((X.atT u).lattice₂ c') (e c) (e c') → c = c'
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


