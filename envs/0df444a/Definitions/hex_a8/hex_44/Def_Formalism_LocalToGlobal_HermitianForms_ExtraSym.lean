-- Prove2me | Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
-- name    : Formalism_LocalToGlobal_HermitianForms_ExtraSym
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:46.784904+00:00
-- url     : https://prove2.me/theorems/a8443a99-e7f9-5784-9e0f-3a89f71fb859
-- title:
--   Extra Sym
-- statement:
--   Definitions and structural lemmas for Extra Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/ExtraSym.lean

import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Forms
def ColsFullS {D : D7} (C : ColsTiedSym D) :=
  { full : Formalism.L2.Herm.FullTiedS D // full.cols = C.herm }
def ColsExtraTiedS {D : D7} {C : ColsTiedSym D} (Fu : ColsFullS C) {L : SizeData₂ D} {hT : GatTies D}
    {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {K : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC}
    (ex : Extra D L hT Gi Gl K Y cX) : Prop :=
  Formalism.L2.Herm.SymmetricExtraCompatibility Fu.1 ex
end Formalism.L2.Forms
end


