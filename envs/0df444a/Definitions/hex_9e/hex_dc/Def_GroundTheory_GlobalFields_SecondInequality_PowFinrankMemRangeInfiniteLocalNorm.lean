-- Prove2me | Definitions.hex_9e.hex_dc.Def_GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
-- name    : GroundTheory_GlobalFields_SecondInequality_PowFinrankMemRangeInfiniteLocalNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:56.978086+00:00
-- url     : https://prove2.me/theorems/9edc2e93-69f4-525e-a2bd-47320343d301
-- title:
--   Pow Finrank Mem Range Infinite Local Norm
-- statement:
--   Definitions and structural lemmas for Pow Finrank Mem Range Infinite Local Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/PowFinrankMemRangeInfiniteLocalNorm.lean

import Mathlib
import Definitions.hex_94.hex_58.Def_GroundTheory_GlobalFields_SecondInequality_Statement
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Module IntermediateField
open GroundTheory.ProfCoh IdeleGroup IdeleNorm SemiLocal
open scoped TensorProduct NumberField.LiesOver
section Splitting
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
variable [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
end Splitting
section LocalNorms
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
end LocalNorms
section Main
universe u
end Main
end GroundTheory.Global


