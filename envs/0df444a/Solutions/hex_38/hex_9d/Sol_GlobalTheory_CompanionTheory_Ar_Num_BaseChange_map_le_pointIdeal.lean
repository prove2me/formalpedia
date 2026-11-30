-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.map_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:32:15.078526+00:00
-- url     : https://prove2.me/submissions/e4d470bd-e179-4b7b-9957-3765b6c33dfc

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_29.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_pointConeMap_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O']
  [Algebra O O'] [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω']
  [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {K : Type} {J : K → Type} (y : (Σ k, J k) → Ω)
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution :
    (pointIdeal O y).map (MvPolynomial.map (algebraMap O O')) ≤
      pointIdeal O' (fun v => algebraMap Ω Ω' (y v)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro h hh
  have h0 : pointConeMap O y h = 0 := hh
  change pointConeMap O' (fun v => algebraMap Ω Ω' (y v)) (MvPolynomial.map (algebraMap O O') h) = 0
  rw [pointConeMap_map, h0, map_zero]
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
