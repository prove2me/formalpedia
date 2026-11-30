-- Prove2me | Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
-- name    : Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:16:49.143118+00:00
-- url     : https://prove2.me/theorems/adc4a18c-9d74-535f-b712-2355696bcf31
-- title:
--   Exists Pol Family Of Mem Gen Of Vs Deg Le
-- statement:
--   Definitions and structural lemmas for Exists Pol Family Of Mem Gen Of Vs Deg Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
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
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
section XX
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)
end XX
section Ctx
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
end Ctx
end Formalism.MainNotions.Pf14


