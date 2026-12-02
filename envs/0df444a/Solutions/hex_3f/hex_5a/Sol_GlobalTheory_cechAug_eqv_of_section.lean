-- Prove2me | solution 1 for GlobalTheory.cechAug_eqv_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:56:25.648441+00:00
-- url     : https://prove2.me/submissions/12115968-ccab-4def-8ec9-e3ca2ac1bfd9

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_24.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoChainsCechOfIsLocallySurjectiveStatement
import Definitions.hex_62.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChangeStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_10.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCechAugmentationEquivOfSection
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_T_etaleCohomologyEquivalence_basic_properties
import Theorems.hex_53.hex_37.Thm_GlobalTheory_T_isLocallySurjective_etale_baseChange
import Theorems.hex_02.hex_00.Thm_P2M_GlobalTheory_T_quasiIso_chains_cech_of_isLocallySurjective__64a98cfbeca5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (Y X : Scheme.{0}) (f : Y ⟶ X) (s : X ⟶ Y),
    s ≫ f = 𝟙 X → Eqv R (cechAug f) F := by
  intro R _ F Y X f s hs
  have hsec : yoneda.map s ≫ yoneda.map f = 𝟙 (yoneda.obj X) := by
    rw [← yoneda.map_comp, hs, yoneda.map_id]
  have hls : Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (yoneda.map f) :=
    (GlobalTheory.T.isLocallySurjective_etale_baseChange).2.1 _ _ (yoneda.map f) (yoneda.map s) hsec
  have hq := GlobalTheory.T.quasiIso_chains_cech_of_isLocallySurjective' R (yoneda.obj Y) (yoneda.obj X) (yoneda.map f) hls
  exact ((GlobalTheory.T.etaleCohomologyEquivalence_basic_properties R F).2.2.1 _ _ (cechAug f)) hq
end GlobalTheory
