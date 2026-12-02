-- Prove2me | Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
-- name    : GroundTheory_AutomorphicForms_HermitianBinaryValues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T12:50:43.946748+00:00
-- url     : https://prove2.me/theorems/ceb47625-caed-59c7-95d7-a46cbeae4eba
-- title:
--   Hermitian Binary Values
-- statement:
--   Definitions and structural lemmas for Hermitian Binary Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
section Algebra
variable {K : Type*} [Field K]
end Algebra
section Archimedean
open NumberField.InfinitePlace.Completion
variable {K : Type*} [Field K] {v : InfinitePlace K}
end Archimedean
section Main
open NumberField.InfinitePlace.Completion
universe u
variable {K : Type u} [Field K] [NumberField K]
section AtL
open scoped NumberField.LiesOver
open GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
variable {γ t : K} [Fact (∀ r : K, r ^ 2 ≠ -γ + t * r)]
end AtL
end Main
end GroundTheory.Automorphic


