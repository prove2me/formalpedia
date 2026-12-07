-- Prove2me | Definitions.hex_02.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorPolIsHomogeneous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorPolIsHomogeneous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:38:20.060312+00:00
-- url     : https://prove2.me/theorems/022fd2fc-7696-5cc4-87a3-a0c2ee15642d
-- title:
--   Minor Pol Is Homogeneous
-- statement:
--   Definitions and structural lemmas for Minor Pol Is Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorPolIsHomogeneous.lean

import Mathlib
import Definitions.hex_e8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInert
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
namespace GlobalTheory.RotJets
end GlobalTheory.RotJets


