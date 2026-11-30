-- Prove2me | Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:59:52.067502+00:00
-- url     : https://prove2.me/theorems/a8d0f23a-8052-57f6-8c60-f81d8a60a65d
-- title:
--   Torus Difference
-- statement:
--   Definitions and structural lemmas for Torus Difference, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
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
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
section Abstract
variable {V : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsAddRightInvariant]
  {L : AddSubgroup V} [Countable L] {D : Set V}
end Abstract
section Scaled
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K n) in

def scaledUnipFD (r M : ℕ) : Set (UPos n r → 𝔸[K]) :=
  {X | (fun p => algebraMap K 𝔸[K] ((M : K)⁻¹) * X p) ∈ unipFundamentalDomain K n r}
variable {r M : ℕ}
variable (K) in

def scaledInfSet (M : ℕ) : Set (InfiniteAdeleRing K) :=
  (fun x => (M : InfiniteAdeleRing K) * x) '' closure (GroundTheory.Global.fundamentalSetInfinite K)
end Scaled
end
end GroundTheory.Automorphic


