-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.E1_nsmul_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:11.625197+00:00
-- url     : https://prove2.me/submissions/64f6cbe6-39a3-49d1-b1b1-4a7d4452186b

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_db.hex_0b.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_nsmul_bijective
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℕ} (hn : IsUnit (n : 𝒪)) :
    Function.Bijective fun P : E1 K W => n • P := by
  have h := MaxIdealPoint.nsmul_bijective (F := formalGroup W) hn
  have : (fun P : E1 K W => n • P) =
      (e1Equiv K W) ∘ (fun x : MaxIdealPoint (formalGroup W) => n • x) ∘ (e1Equiv K W).symm := by
    funext P
    simp [map_nsmul]
  rw [this]
  exact (e1Equiv K W).bijective.comp (h.comp (e1Equiv K W).symm.bijective)
end GroundTheory.Arith.Abelian
