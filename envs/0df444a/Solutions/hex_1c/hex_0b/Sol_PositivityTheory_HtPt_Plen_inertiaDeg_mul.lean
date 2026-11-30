-- Prove2me | solution 1 for PositivityTheory.HtPt.Plen.inertiaDeg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:01.481551+00:00
-- url     : https://prove2.me/submissions/742ee3f9-660d-4af8-b6a2-591d572388ce

import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot
import Definitions.hex_35.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFiniteBirationalLength
import Definitions.hex_a9.hex_1f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PlenPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing IsDedekindDomain GroundTheory.Heights₂.Heights
namespace PositivityTheory.HtPt.Plen
theorem _root_.solution (k A B : Type) [Field k] [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [Module.Finite A B]
    (𝔫 : Ideal B) [𝔫.IsMaximal] :
    𝔫.inertiaDeg A * Module.finrank k (ResidueField A) = Module.finrank k (B ⧸ 𝔫) := by
  have hmax : (𝔫.under A).IsMaximal := Ideal.IsMaximal.under A 𝔫
  have hu : 𝔫.under A = maximalIdeal A := IsLocalRing.eq_maximalIdeal hmax
  haveI : 𝔫.LiesOver (maximalIdeal A) := ⟨hu.symm⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) 𝔫]
  letI : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  letI : Field (B ⧸ 𝔫) := Ideal.Quotient.field _
  haveI : IsScalarTower k (A ⧸ maximalIdeal A) (B ⧸ 𝔫) := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    rw [IsScalarTower.algebraMap_apply k B (B ⧸ 𝔫), IsScalarTower.algebraMap_apply k A B]
    rfl
  rw [mul_comm]
  exact Module.finrank_mul_finrank k (A ⧸ maximalIdeal A) (B ⧸ 𝔫)
end PositivityTheory.HtPt.Plen
