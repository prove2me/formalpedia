-- Prove2me | solution 1 for GroundTheory.Global.Modulus.rayClassGroupGalEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:47:51.073523+00:00
-- url     : https://prove2.me/submissions/a7ea49e1-3376-4dc0-b332-92e74236f0a8

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global.Modulus
theorem _root_.solution (x : IdeleGroup K) :
    𝔪.rayClassGroupGalEquiv Ω (QuotientGroup.mk x) =
      reciprocityMap K (𝔪.rayClassField Ω) (IdeleClassGroup.mk K x) := by
  rw [rayClassGroupGalEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    ← quotientMapCongruenceEquiv_mk, MulEquiv.symm_apply_apply]
  rfl
end GroundTheory.Global.Modulus
