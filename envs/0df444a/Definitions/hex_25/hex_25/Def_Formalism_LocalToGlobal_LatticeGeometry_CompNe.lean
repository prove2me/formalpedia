-- Prove2me | Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
-- name    : Formalism_LocalToGlobal_LatticeGeometry_CompNe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:54:21.143073+00:00
-- url     : https://prove2.me/theorems/2525c044-3129-4e0f-a986-ee44eb7c8eeb
-- title:
--   Comp Ne
-- statement:
--   Definitions and structural lemmas for Comp Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CompNe.lean

import Definitions.hex_c8.hex_c0.Def_Formalism_LocalToGlobal_LatticeGeometry_NormDetInf
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_94.hex_62.Def_Formalism_LocalToGlobal_LatticeGeometry_AmpleOnAbelianBase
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
namespace Formalism.L2.Geo
structure ShimU (D : D7) (G : DV.Geo D.what₂.LL) {Lev : Type}
    (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (ng : NgPkg) (w : Dat D Lev) where

  Comp : Type
  [compFin : Fintype Comp]
  [compNe : Nonempty Comp]

  cx : CxPkg D.what₂.Tau w.N w.j Comp

  alg : AlgPkg G D.what₂.Tau w.N Comp

  pad : PadPkg D w.N w.j Comp jC ng
attribute [instance] ShimU.compFin ShimU.compNe
end Formalism.L2.Geo


