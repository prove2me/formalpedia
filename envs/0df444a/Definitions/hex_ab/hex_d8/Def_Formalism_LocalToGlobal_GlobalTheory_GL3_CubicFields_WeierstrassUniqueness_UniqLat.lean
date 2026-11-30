-- Prove2me | Definitions.hex_ab.hex_d8.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqLat
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_UniqLat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:30.261187+00:00
-- url     : https://prove2.me/theorems/abd88388-693f-5bad-93dc-8c5bc2ede1c2
-- title:
--   Uniq Lat
-- statement:
--   Definitions and structural lemmas for Uniq Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/WeierstrassUniqueness/UniqLat.lean

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
def UniqLat : Prop :=
  ∀ Λ Λ' : AddSubgroup ℂ, IsLat Λ → IsLat Λ' → Formalism.MainNotions.TaylorLogMetric.g2 Λ = Formalism.MainNotions.TaylorLogMetric.g2 Λ' →
    Formalism.MainNotions.TaylorLogMetric.g3 Λ = Formalism.MainNotions.TaylorLogMetric.g3 Λ' → Λ = Λ'
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
end


