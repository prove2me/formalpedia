-- Prove2me | solution 1 for LateralTheory.E.LeafProjModelPf.leafImageIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:42.047555+00:00
-- url     : https://prove2.me/submissions/d02ebcec-50d0-4ded-a593-a29267cd6dba

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Theorems.hex_05.hex_b8.Thm_LateralTheory_E_LeafProjModelPf_image_isReduced
import Theorems.hex_1b.hex_f0.Thm_LateralTheory_E_LeafProjModelPf_image_irreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPf
namespace LateralTheory.E.LeafProjModelPf
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] (hX : IsIntegral X) :
    IsIntegral f.image := by
  have := image_isReduced f
  have := image_irreducible f
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end LateralTheory.E.LeafProjModelPf
