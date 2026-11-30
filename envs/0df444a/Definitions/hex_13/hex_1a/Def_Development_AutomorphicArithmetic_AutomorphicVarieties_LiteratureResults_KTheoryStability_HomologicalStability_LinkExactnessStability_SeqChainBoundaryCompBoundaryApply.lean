-- Prove2me | Definitions.hex_13.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryCompBoundaryApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:12.85161+00:00
-- url     : https://prove2.me/theorems/131a5dfd-f207-538d-adcf-f2018788bd97
-- title:
--   Seq Chain Boundary Comp Boundary Apply
-- statement:
--   Definitions and structural lemmas for Seq Chain Boundary Comp Boundary Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/SeqChainBoundaryCompBoundaryApply.lean

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
namespace GlobalTheory.SeqCx.BdBd
noncomputable def consMap (V : Type) (x : V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun l : List V => x :: l)
end GlobalTheory.SeqCx.BdBd
namespace GlobalTheory.SeqCx
end GlobalTheory.SeqCx
section
open GlobalTheory.SeqCx Matrix
end


