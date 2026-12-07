-- Prove2me | Definitions.hex_49.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulReal
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:26.136419+00:00
-- url     : https://prove2.me/theorems/498da0b5-6a23-5847-9ad3-35caeba4867c
-- title:
--   Eul Real
-- statement:
--   Definitions and structural lemmas for Eul Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/EulerProducts/EulReal.lean

import Definitions.hex_25.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_EulDefs
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
namespace Ad3.GP
abbrev uniqueInfinitePlaceRat : Unique (InfinitePlace ℚ) :=
  ⟨⟨wR⟩, fun w => Subsingleton.elim w wR⟩
attribute [local instance] uniqueInfinitePlaceRat
theorem continuous_eR : Continuous eR :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal wR_isReal).continuous
theorem continuous_eR_symm : Continuous eR.symm :=
  (InfinitePlace.Completion.isometryEquivRealOfIsReal wR_isReal).symm.continuous
def eRu : (wR.Completion)ˣ ≃ₜ ℝˣ where
  toFun := Units.map eR.toRingHom.toMonoidHom
  invFun := Units.map eR.symm.toRingHom.toMonoidHom
  left_inv _ := Units.ext (eR.symm_apply_apply _)
  right_inv _ := Units.ext (eR.apply_symm_apply _)
  continuous_toFun := Units.continuous_map continuous_eR
  continuous_invFun := Units.continuous_map continuous_eR_symm
def aRh : (InfiniteAdeleRing ℚ)ˣ ≃ₜ ℝˣ :=
  (infiniteUnitsEquiv ℚ).toHomeomorph.trans
    ((Homeomorph.piUnique fun w : InfinitePlace ℚ => (w.Completion)ˣ).trans eRu)
end Ad3.GP


