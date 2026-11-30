-- Prove2me | Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSubmoduleSupportClosed
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:48:42.147514+00:00
-- url     : https://prove2.me/theorems/b27e0b09-6338-435e-84ef-cf0059e4826e
-- title:
--   Schwartz Submodule Support Closed
-- statement:
--   Definitions and structural lemmas for Schwartz Submodule Support Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSubmoduleSupportClosed.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
noncomputable section
namespace GlobalTheory.SBRestrict
variable {k : Type} [Field k] {Y Y' : Type}
open Classical in

def ext (I : Set (Y × Y')) (s : Matrix {p : Y × Y' // p ∉ I} Unit k) : Matrix Y Y' k :=
  fun r q => if h : (r, q) ∈ I then 0 else s ⟨(r, q), h⟩ ()
def proj (I : Set (Y × Y')) (t : Matrix Y Y' k) : Matrix {p : Y × Y' // p ∉ I} Unit k :=
  fun j _ => t j.1.1 j.1.2
variable [TopologicalSpace k]
end GlobalTheory.SBRestrict
namespace GlobalTheory.SBRestrict
end GlobalTheory.SBRestrict


