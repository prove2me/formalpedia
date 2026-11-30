-- Prove2me | Definitions.hex_8d.hex_e2.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSub
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSub
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:29.45703+00:00
-- url     : https://prove2.me/theorems/8de2b66e-aad2-5565-9499-c36e479a1737
-- title:
--   Std Sub
-- statement:
--   Definitions and structural lemmas for Std Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/StdSub.lean

import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.MainNotions.G
variable {p n' : ℕ} [hp : Fact p.Prime] {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
end Formalism.L2.G


