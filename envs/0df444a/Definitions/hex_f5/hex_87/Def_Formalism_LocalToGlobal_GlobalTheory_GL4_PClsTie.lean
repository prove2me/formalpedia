-- Prove2me | Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T19:10:49.464525+00:00
-- url     : https://prove2.me/theorems/f5877220-791d-50f6-bd50-56de85025ace
-- title:
--   PCls Tie
-- statement:
--   Definitions and structural lemmas for PCls Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTie.lean

import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
def FramesStep (D : D7) (u : D.what₂.Word) (i : ℕ) : Prop :=
  ∃ e : (D.mem u).C.cls i → Fin (D.R.N i) → (D.sp.X i).V,
    (∀ c a, e c a ∈ Formalism.MainNotions.flipTwoThree.dualSub (D.sp.X i) (D.clsLat u i c)) ∧
    ∀ c c', Formalism.MainNotions.flipTwoThree.SameCls (D.sp.X i) (Formalism.MainNotions.flipTwoThree.Tu D u * D.host.g 0 * D.host.g 1) (D.clsLat u i c)
      (D.clsLat u i c') (e c) (e c') → c = c'
def ClauseP (D : D7) (u : D.what₂.Word) : Prop :=
  ∃ LP : (D.fm u).clsP → Submodule (𝓞 D.host.E) D.sp.X'.V,
    (∀ c, Submodule.IsLattice D.host.E (LP c) ∧ Formalism.MainNotions.flipTwoThree.LatT D.sp.X' 1 (LP c)) ∧
    ∃ e : (D.fm u).clsP → Fin (D.R.N D.R.m - 1) → D.sp.X'.V,
      (∀ c a, e c a ∈ Formalism.MainNotions.flipTwoThree.dualSub D.sp.X' (LP c)) ∧
      ∀ c c', Formalism.MainNotions.flipTwoThree.SameCls D.sp.X' (Formalism.MainNotions.flipTwoThree.Tu D u * D.host.g 0 * D.host.g 1) (LP c) (LP c') (e c) (e c') →
        c = c'
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


