-- Prove2me | Definitions.hex_eb.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:19.823018+00:00
-- url     : https://prove2.me/theorems/ebd29f9f-5e8e-4c38-aa28-ed152e35961f
-- title:
--   Prod EApprox Close
-- statement:
--   Definitions and structural lemmas for Prod EApprox Close, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxClose.lean

import Mathlib
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
namespace Formalism.L2.SG.Pf.ProdEApprox
section Proj
variable {A : Type*} [CommRing A] {n : ℕ}
end Proj
section Close
open Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} {L : LocAt F E sig p} {n : ℕ}
end Close
end Formalism.L2.SG.Pf.ProdEApprox


