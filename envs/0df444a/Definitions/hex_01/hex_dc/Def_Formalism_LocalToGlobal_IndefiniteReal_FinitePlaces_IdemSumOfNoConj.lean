-- Prove2me | Definitions.hex_01.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSumOfNoConj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:51:32.876727+00:00
-- url     : https://prove2.me/theorems/01dca002-4d4d-572b-8f69-01a5e0f0c75f
-- title:
--   Idem Sum Of No Conj
-- statement:
--   Definitions and structural lemmas for Idem Sum Of No Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemSumOfNoConj.lean

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions IsDedekindDomain NumberField Formalism.L2.Theta
namespace Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def PbNotConj (C : Formalism.L2.Host.CharFrame D) : Prop :=
  ∀ (k : Fin 2) (PP PP' : Formalism.L2.DIV.Pl D.host.E), C.P.Div k PP → C.P.Div k PP' → ¬ Lev.IsConjPl (D := D) PP PP'
section Links
open Formalism.IndefR.Links
variable {T : Type}
variable {G : Type} [Group G] [Fintype G] {Pl0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end Links
end Formalism.IndefR.Fin


