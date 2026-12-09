-- Prove2me | Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRank
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLTameOfFinitenessAtRank
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T20:56:12.459757+00:00
-- url     : https://prove2.me/theorems/1ecb47b0-2022-5cc6-81cc-feaf9800fbf3
-- title:
--   Automorphic Form GLTame Of Finiteness At Rank
-- statement:
--   Definitions and structural lemmas for Automorphic Form GLTame Of Finiteness At Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFormGLTameOfFinitenessAtRank.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_fd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGrowthOfFinite
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessAutomorphicGLOfEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology GlobalTheory.HCF
namespace GlobalTheory.AutGrowth.RankLocal
open GlobalTheory.AutGrowth.KilledFin GlobalTheory.AutGrowth.SmoothFinite
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.AutGrowth.RankLocal
end


