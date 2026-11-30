-- Prove2me | Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
-- name    : Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:02:59.761056+00:00
-- url     : https://prove2.me/theorems/1adba2d4-8d34-4a39-992b-368496492ee6
-- title:
--   Leading Depth One Mem Closure
-- statement:
--   Definitions and structural lemmas for Leading Depth One Mem Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
section Mon
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
def Ctx.Ds (s : Fin n') : PP := X.sb (Dtop p n' O X.Fr X.hH.2.2.1 X.g (s.val : ℤ))
def mn_ns (r : ℕ) {n' k : ℕ} (mon : TV n' k →₀ ℕ) (s : Fin n') : ℕ :=
  ∑ v ∈ (mon.support.filter (fun v => IsNormal r v)).filter (fun v => v.1 = s), mon v
end Mon
end Formalism.MainNotions.G.symbolGeneratorData


