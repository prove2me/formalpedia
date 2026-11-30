-- Prove2me | Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
-- name    : GroundTheory_AutomorphicForms_ReductionMahler
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:11:53.17887+00:00
-- url     : https://prove2.me/theorems/68ce5899-86ad-47ea-913b-41c0e4e0467c
-- title:
--   Reduction Mahler
-- statement:
--   Definitions and structural lemmas for Reduction Mahler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionMahler.lean

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
import Theorems.hex_2f.hex_6b.Thm_GroundTheory_Automorphic_AdelicGLn_discreteTopology_rationalGL
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_90.hex_57.Thm_GroundTheory_Global_IdeleGroup_isClosed_normOneSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K n) in

def normOneGL : Subgroup (AdelicGLn.AdelicGL K n) :=
  (normOneSubgroup K).comap (AdelicGLn.det K n)
theorem isClosed_normOneGL : IsClosed (normOneGL K n : Set (AdelicGLn.AdelicGL K n)) :=
  (isClosed_normOneSubgroup K).preimage (AdelicGLn.continuous_det K n)
variable (K n) in

abbrev rationalGLOne : Subgroup (normOneGL K n) :=
  (AdelicGLn.rationalGL K n).subgroupOf (normOneGL K n)
instance locallyCompactSpace_normOneGL : LocallyCompactSpace (normOneGL K n) :=
  isClosed_normOneGL.isClosedEmbedding_subtypeVal.locallyCompactSpace
instance discreteTopology_rationalGLOne : DiscreteTopology (rationalGLOne K n) := by
  have := AdelicGLn.discreteTopology_rationalGL K n
  let f : rationalGLOne K n → AdelicGLn.rationalGL K n := fun x => ⟨(x : normOneGL K n), x.2⟩
  refine DiscreteTopology.of_continuous_injective (f := f) ?_ ?_
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · intro x y hxy
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h1)
end Reduction
end
end GroundTheory.Automorphic


