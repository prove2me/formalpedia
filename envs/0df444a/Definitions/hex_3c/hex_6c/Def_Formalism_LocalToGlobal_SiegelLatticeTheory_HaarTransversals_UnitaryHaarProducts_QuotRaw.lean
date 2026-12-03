-- Prove2me | Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:57:38.065861+00:00
-- url     : https://prove2.me/theorems/3c6cfe47-6dfe-512d-81fb-d68610f4b379
-- title:
--   Quot Raw
-- statement:
--   Definitions and structural lemmas for Quot Raw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/QuotRaw.lean

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
namespace Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
section Blocks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Blocks
section FrameOf
variable {ε : Fin (2 * r + k + 1) → Bool}
end FrameOf
section QuotRaw
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ}
end QuotRaw
section QuotRaw2
end QuotRaw2
end Formalism.L2.SG.Pf.WFL


