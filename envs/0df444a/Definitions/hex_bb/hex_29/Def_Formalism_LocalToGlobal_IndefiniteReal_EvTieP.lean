-- Prove2me | Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
-- name    : Formalism_LocalToGlobal_IndefiniteReal_EvTieP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:24.29216+00:00
-- url     : https://prove2.me/theorems/bb29d744-9aad-5230-b238-70c535c5ab3c
-- title:
--   Ev Tie P
-- statement:
--   Definitions and structural lemmas for Ev Tie P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix
noncomputable section
namespace Formalism.IndefR.Links.EvTie
open Formalism.L2.DIV Formalism.IndefR.Cx
section Block
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end Block
section Face
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Face
section Ok
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Ok
end Formalism.IndefR.Links.EvTie
end


