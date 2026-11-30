-- Prove2me | Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T16:20:11.051251+00:00
-- url     : https://prove2.me/theorems/8a03939a-0918-56ed-a9e5-18c13e49f8a0
-- title:
--   NZLev K
-- statement:
--   Definitions and structural lemmas for NZLev K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevK.lean

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
abbrev gatC : GAtP p where
  O := O
  Kf := Kf
  P := P
  comp := C
  lev := fun _ => levB P hp
  e := 0
def Fb (c : C) : (gatC P hp C).Fn := fun (c' : C) (L : P.Tup) => if c' = c then valE P hp L else 0
variable (v0 : Fin P.nV)
end Formalism.BasicNotions.Examples₂.NZ


