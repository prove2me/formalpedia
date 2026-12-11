-- Prove2me | solution 1 for GlobalTheory.Obs.PrimitivePullback.pullHO1_pull_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:51.820814+00:00
-- url     : https://prove2.me/submissions/9f6c349a-0770-48ee-accf-10efd598fb29

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxesO1OfProjectiveRankCupStatement
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafPullbackRelationsBasicStatement
import Definitions.hex_c1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTwoDiagonalAdditiveEqZeroProjectiveStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1VanishStatement
import Definitions.hex_16.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveClassDegreeTwoStructureSheafVanish
import Theorems.hex_b0.hex_f1.Thm_GlobalTheory_Obs_PrimitivePullback_pullHO1_congr
import Theorems.hex_fe.hex_68.Thm_GlobalTheory_Obs_PrimitivePullback_pullHO1_self
import Theorems.hex_00.hex_7f.Thm_GlobalTheory_Obs_PrimitivePullback_pullHO1_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.PrimitivePullback
variable {R : Type} [CommRing R]
namespace GlobalTheory.Obs.PrimitivePullback
theorem _root_.solution {A B : Over (Sp R)} (f : B ⟶ A) (g : A ⟶ B) (e : g ≫ f = 𝟙 A) (a : HO1 A.hom) :
    pullHO1 (overW g) (pullHO1 (overW f) a) = a := by
  rw [pullHO1_comp]
  have h' : 𝟙 A.left ≫ A.hom = A.hom ≫ spMap (RingHom.id R) := by
    rw [← Over.id_left]; exact overW (𝟙 A)
  rw [pullHO1_congr (show (g ≫ f).left = 𝟙 A.left by rw [e]; rfl) _ h', pullHO1_self]
end GlobalTheory.Obs.PrimitivePullback
