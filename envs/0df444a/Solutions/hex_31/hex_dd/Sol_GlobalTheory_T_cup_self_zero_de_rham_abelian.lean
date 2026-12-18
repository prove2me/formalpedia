-- Prove2me | solution 1 for GlobalTheory.T.cup_self_zero_de_rham_abelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:35:18.594502+00:00
-- url     : https://prove2.me/submissions/d4076b9c-d535-453e-96fb-e5d0963fec16

import Mathlib
import Definitions.hex_ee.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupSelfZeroDeRhamAbelian
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_4c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupSelfZeroDeRhamAbelianStatement
import Theorems.hex_96.hex_95.Thm_GlobalTheory_AbCoh_cupHH_self_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ a : HH1 A.hom, cupHH A.hom a a = 0 := by
  first | exact @GlobalTheory.AbCoh.cupHH_self_eq_zero | exact GlobalTheory.AbCoh.cupHH_self_eq_zero | (intros; apply GlobalTheory.AbCoh.cupHH_self_eq_zero <;> assumption)
end _root_.GlobalTheory.T
