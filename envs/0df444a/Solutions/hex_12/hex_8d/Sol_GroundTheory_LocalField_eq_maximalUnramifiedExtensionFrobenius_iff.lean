-- Prove2me | solution 1 for GroundTheory.LocalField.eq_maximalUnramifiedExtensionFrobenius_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T08:52:50.971801+00:00
-- url     : https://prove2.me/submissions/fa5eeaf2-f149-4a66-b0c1-0a91c05f951d

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_26.Def_GroundTheory_LocalFields_UnramifiedRootsOfUnity
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_e8.hex_d0.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ProfiniteInteger
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_26.hex_0b.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Frobenius
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Theorems.hex_d7.hex_b7.Thm_GroundTheory_LocalField_unramifiedDegree_eq_ofAdd_one_iff
import Theorems.hex_30.hex_e9.Thm_GroundTheory_LocalField_unramifiedDegree_maximalUnramifiedExtensionFrobenius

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
open GroundTheory GroundTheory.LocalField
open ValuativeRel IntermediateField GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω]
variable [HasUnramifiedRoots K Ω]
variable [IsGalois K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (ρ : maximalUnramifiedExtension K Ω ≃ₐ[K] maximalUnramifiedExtension K Ω) :
    ρ = maximalUnramifiedExtensionFrobenius K Ω ↔
      ∀ ξ ∈ unramifiedRoots K (maximalUnramifiedExtension K Ω), ρ ξ = ξ ^ Nat.card 𝓀[K] := by
  rw [← unramifiedDegree_eq_ofAdd_one_iff,
    ← unramifiedDegree_maximalUnramifiedExtensionFrobenius (K := K) (Ω := Ω)]
  exact unramifiedDegree_maximalUnramifiedExtension_injective.eq_iff.symm
end GroundTheory.LocalField
