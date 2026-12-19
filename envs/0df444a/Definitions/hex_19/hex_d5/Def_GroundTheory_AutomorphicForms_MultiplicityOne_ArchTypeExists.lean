-- Prove2me | Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:20:25.097306+00:00
-- url     : https://prove2.me/theorems/19d533e7-8589-5409-bb47-437847d24511
-- title:
--   Arch Type Exists
-- statement:
--   Definitions and structural lemmas for Arch Type Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/ArchTypeExists.lean

import Mathlib
import Definitions.hex_56.hex_e8.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FinitePart
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
namespace GroundTheory.Automorphic
noncomputable section
namespace MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep (normOneGL K n) H}
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
end MultiplicityOne
end
end GroundTheory.Automorphic


