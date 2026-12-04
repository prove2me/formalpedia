-- Prove2me | Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlobalSectionsDimNefPowTensorAmpleIsBi
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGlobalSectionsDimNefPowTensorAmpleIsBi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:18:17.178086+00:00
-- url     : https://prove2.me/theorems/71588613-e759-5847-be0c-1bd9b535dba8
-- title:
--   Line Bundle Global Sections Dim Nef Pow Tensor Ample Is Bi
-- statement:
--   Definitions and structural lemmas for Line Bundle Global Sections Dim Nef Pow Tensor Ample Is Bi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleGlobalSectionsDimNefPowTensorAmpleIsBi.lean

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
namespace GlobalTheory.NefGrowth
section SlopeTestRemainingChoices
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]
end SlopeTestRemainingChoices
open GlobalTheory.Published
end GlobalTheory.NefGrowth


