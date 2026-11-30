-- Prove2me | Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:37:19.175248+00:00
-- url     : https://prove2.me/theorems/801b7631-a5ab-4e91-8521-faa6404bdab6
-- title:
--   Edge Plane
-- statement:
--   Definitions and structural lemmas for Edge Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgePlane.lean

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
section Col
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
def dD (Qq : Type) [Field Qq] (p r k : ℕ) : Matrix (Fin k) (Fin k) Qq :=
  Matrix.diagonal fun c => if c.val < r then ((p : Qq))⁻¹ else 1
end Col
section Witt
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
def Ng (φ : WF p n' ≃+* W) (g : Matrix (Fin k) (Fin k) (WF p n')) : Matrix (Fin k) (Fin k) W :=
  fun i c => φ (g⁻¹ c i)
def Ngi (φ : WF p n' ≃+* W) (g : Matrix (Fin k) (Fin k) (WF p n')) : Matrix (Fin k) (Fin k) W :=
  fun i c => φ (g c i)
end Witt
end Formalism.MainNotions.Pf14


