-- Prove2me | solution 1 for GlobalTheory.AbCoh.AxesSq.pO1_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:37.666865+00:00
-- url     : https://prove2.me/submissions/01f41d40-01e7-425c-9a8a-a5c28dd18344

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeAndSquareStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyAbelianVarietyAlgClosedStatement
import Definitions.hex_a4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureCohomologyResidueFieldFibreStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupIdStatement
import Definitions.hex_c7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsConstantAfterBaseChangeOfAbelianSStatement
import Definitions.hex_45.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitInjectiveOfForallPrimeBaseChangeFieldInject
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSquareAffineH1Vanish
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AxesVanishingNoetherianAbelian
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_AbCoh_AxesSq_pull1_congr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_26.hex_c9.Thm_GlobalTheory_T_structureSheafCohomology_pullback_comp_cup_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.AxesSq
namespace GlobalTheory.AbCoh.AxesSq
theorem _root_.solution {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {A Y : Over (Sp R)} {B Z : Over (Sp K)}
    (f : Y ⟶ A) (f' : Z ⟶ B) (pr : Z.left ⟶ Y.left) (pr' : B.left ⟶ A.left)
    (hpb : pr ≫ Y.hom = Z.hom ≫ spMap (algebraMap R K)) (hpb' : pr' ≫ A.hom = B.hom ≫ spMap (algebraMap R K))
    (hc : f'.left ≫ pr' = pr ≫ f.left) (c : HO1 A.hom) :
    pO1 f' (pullHO1 hpb' c) = pullHO1 hpb (pO1 f c) := by
  have h1 : (f'.left ≫ pr') ≫ A.hom = Z.hom ≫ spMap (algebraMap R K) := by
    rw [Category.assoc, hpb', ← Category.assoc, Over.w]
  have h2 : (pr ≫ f.left) ≫ A.hom = Z.hom ≫ spMap (algebraMap R K) := by rw [← hc]; exact h1
  have E1 := (GlobalTheory.T.structureSheafCohomology_pullback_comp_cup_id.1 R K A.left B.left A.hom B.hom (algebraMap R K) pr' hpb' K Z.left Z.hom (RingHom.id K)
    f'.left (ovw f') (algebraMap R K) (f'.left ≫ pr') h1 rfl (fun _ ↦ rfl)).1 c
  have E2 := (GlobalTheory.T.structureSheafCohomology_pullback_comp_cup_id.1 R R A.left Y.left A.hom Y.hom (RingHom.id R) f.left (ovw f) K Z.left Z.hom (algebraMap R K)
    pr hpb (algebraMap R K) (pr ≫ f.left) h2 rfl (fun _ ↦ rfl)).1 c
  unfold pO1
  rw [E1, E2]
  exact pull1_congr hc h1 h2 c
end GlobalTheory.AbCoh.AxesSq
