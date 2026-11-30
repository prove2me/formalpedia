-- Prove2me | Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:30:58.623547+00:00
-- url     : https://prove2.me/theorems/06cf92d8-9e52-4148-ad7d-3d76fe9fe256
-- title:
--   Lowest Invariant Le Delta
-- statement:
--   Definitions and structural lemmas for Lowest Invariant Le Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LowestInvariantLeDelta.lean

import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
def vt_G (P : Places p O Kf) : GAtP p where
  O := O
  Kf := Kf
  P := P
  comp := PEmpty
  lev := fun x => x.elim
  e := 0
end Formalism.MainNotions.FormalGroupSystem.Pf
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
end Formalism.MainNotions.FormalGroupSystem.Pf


