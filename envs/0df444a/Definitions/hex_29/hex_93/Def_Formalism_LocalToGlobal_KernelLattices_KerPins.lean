-- Prove2me | Definitions.hex_29.hex_93.Def_Formalism_LocalToGlobal_KernelLattices_KerPins
-- name    : Formalism_LocalToGlobal_KernelLattices_KerPins
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:55:28.434348+00:00
-- url     : https://prove2.me/theorems/299388e9-da38-527b-aa66-5c76c95d4b79
-- title:
--   Ker Pins
-- statement:
--   Definitions and structural lemmas for Ker Pins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KerPins.lean

import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_d5.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KerChTie
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.Ker
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}
structure KerPins (R : Formalism.L2.RecT ex) : Prop where

  ch : R.T.ker.ChTie

  adapted : R.T.ker.Adapted

  top : R.T.ker.TopPinned
end Formalism.L2.Ker


