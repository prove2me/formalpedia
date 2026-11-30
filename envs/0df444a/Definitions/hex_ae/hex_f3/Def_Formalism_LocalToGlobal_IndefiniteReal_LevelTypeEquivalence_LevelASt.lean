-- Prove2me | Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:42:15.648261+00:00
-- url     : https://prove2.me/theorems/aef395ab-1238-5dee-88fb-a23768f07be4
-- title:
--   Level ASt
-- statement:
--   Definitions and structural lemmas for Level ASt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/LevelASt.lean

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta NumberField
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def LevOKBase : Prop :=
  ∀ (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ)
    (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank), Lev.IsBaseFrame V β Λ N →
    IsLevelA V (Formalism.L2.DIV.lev D.sp.cm V.gram β L) ∧
    ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧
      ∀ k ∈ U, k ∈ GfC V → k ∈ Lev.levG V β L ∧ Lev.levChi V β L k = 1
end Formalism.IndefR.Eqv
end


