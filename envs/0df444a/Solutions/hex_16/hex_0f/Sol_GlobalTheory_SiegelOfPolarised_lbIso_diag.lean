-- Prove2me | solution 1 for GlobalTheory.SiegelOfPolarised.lbIso_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:32:46.067366+00:00
-- url     : https://prove2.me/submissions/f9a2d511-b7ec-47a6-a998-8054f537d7a3

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegPreOfPolAV
import Theorems.hex_00.hex_9e.Thm_GlobalTheory_SiegelOfPolarised_prod_lam
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_ca.Thm_GlobalTheory_PrimNorm_hasGen_iff
import Theorems.hex_15.hex_ca.Thm_GlobalTheory_PrimNorm_lbIso_nested
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SiegelOfPolarised
open PrimNorm
namespace GlobalTheory.SiegelOfPolarised
theorem _root_.solution (hL : Out.Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : Out.PolAV S) :
    LBIso (lbPow P.L 2) ((abelian₂ P.A P.L).pull (lift (𝟙 P.A) (𝟙 P.A)).left) := by
  refine LBIso.symm (lbIso_nested P.isLB _ _ _ _ _ _ ?_)
  rw [Fintype.prod_unique, zpow_one]
  refine (prod_lam _ _ (cls P.L)).trans ?_
  rw [Fintype.prod_unique]
  have a := (hasGen_iff P.isLB _ _).1 (hL.mulPull S P 2)
  have b := (hasGen_iff P.isLB _ _).1 (MulPull.HasGen.pull (K := PUnit) P.rigid (toUnit P.A).left)
  rw [Fin.prod_univ_two] at a
  rw [Fintype.prod_unique, zpow_one] at b
  have a' : cls P.L (𝟙 P.A.left) ^ (4 : ℤ) * cls P.L (𝟙 P.A ^ 2).left ^ (-1 : ℤ) = 1 := a
  have b' : cls P.L (1 : P.A ⟶ P.A).left = 1 := b
  rw [pow_two, zpow_neg, zpow_one, mul_inv_eq_one] at a'
  show cls P.L (𝟙 P.A * 𝟙 P.A).left * (cls P.L (𝟙 P.A.left))⁻¹ * (cls P.L (𝟙 P.A.left))⁻¹ *
    cls P.L (1 : P.A ⟶ P.A).left = cls P.L (𝟙 P.A.left) ^ (2 : ℤ)
  rw [← a', b']
  group
end GlobalTheory.SiegelOfPolarised
