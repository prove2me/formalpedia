-- Prove2me | solution 1 for GlobalTheory.EtC.kerLaurent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:51:41.185778+00:00
-- url     : https://prove2.me/submissions/81ba3104-3434-4b8f-a478-c79a9d1fe605

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
import Theorems.hex_50.hex_49.Thm_GlobalTheory_EtC_KerLaurent_cobd_laurent
import Theorems.hex_e4.hex_ff.Thm_GlobalTheory_EtC_GmPhiNat_isUnit_gamma
import Theorems.hex_3d.hex_97.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_C
import Theorems.hex_0d.hex_03.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_T
import Theorems.hex_2f.hex_9e.Thm_GlobalTheory_EtC_GmStep_laurentMap_T
import Theorems.hex_b0.hex_39.Thm_GlobalTheory_EtC_GmStep_laurentMap_isIntegral
import Theorems.hex_da.hex_8e.Thm_GlobalTheory_EtC_GmStep_laurentMap_ker
import Theorems.hex_36.hex_40.Thm_GlobalTheory_EtC_GmStep_spec_integral_surj
import Theorems.hex_79.hex_8d.Thm_GlobalTheory_EtC_b4
import Theorems.hex_79.hex_0f.Thm_GlobalTheory_T_etaleCohomology_one_cechCocycle_of_pullback_zero
import Theorems.hex_3c.hex_8f.Thm_GlobalTheory_T_simplicialCochain_classes_basic_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
open GlobalTheory.EtC.KerLaurent
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'],
    Algebra.IsIntegral A A' → RingHom.ker (algebraMap A A') ≤ nilradical A → IsUnit (q : A) →
    (∀ j : ℤ, Subsingleton (Ht q (sp A) 1 j)) → ∀ (i : ℤ) (x : Ht q (sp (LaurentPolynomial A)) 1 i),
    pull _ (spMap (laurentMap (algebraMap A A'))) _ 1 x = 0 → x = 0 := by
  intro q _ A A' _ _ _ hint hker hq hA i x hx
  have hi : (algebraMap A A').IsIntegral := fun a => hint.isIntegral a
  have hlm : GmStep.laurentMap (algebraMap A A') = laurentMap (algebraMap A A') :=
    laurent_ext (fun a => by
      rw [GmStep.laurentMap_C]
      exact (RingHom.congr_fun (GmPhiNat.laurentMap_C _) a).symm)
      (by rw [GmStep.laurentMap_T, GmPhiNat.laurentMap_T])
  obtain ⟨hf1, hf2⟩ := GmStep.spec_integral_surj (laurentMap (algebraMap A A'))
    (hlm ▸ GmStep.laurentMap_isIntegral _ hi) (hlm ▸ GmStep.laurentMap_ker _ hker)
  have hE := GlobalTheory.EtC.b4 q (fT A A') (GmPhiNat.isUnit_gamma q A hq) i
  obtain ⟨σ, hσ, hcls⟩ := GlobalTheory.T.etaleCohomology_one_cechCocycle_of_pullback_zero (ZMod q) (tw q i) _ _ (fT A A') x hx
  obtain ⟨τ, rfl⟩ := cobd_laurent A A' q hint hker hq hA i σ hσ
  have h0 := (GlobalTheory.T.simplicialCochain_classes_basic_properties (ZMod q) (tw q i) (cech (fT A A')) 0).2.2.2.1 τ _ hcls
  exact (hE 1).1 (by rw [map_zero]; exact h0)
end GlobalTheory.EtC
