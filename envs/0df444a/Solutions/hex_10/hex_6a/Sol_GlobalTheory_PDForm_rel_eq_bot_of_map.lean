-- Prove2me | solution 1 for GlobalTheory.PDForm.rel_eq_bot_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:39.313482+00:00
-- url     : https://prove2.me/submissions/c6e604f2-9024-4a3a-9f2d-9581437b4ade

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_59.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_3d.hex_7f.Thm_GlobalTheory_CrysConn_isDPDer_of_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable (R : Type) [CommRing R] {B : Type} [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
attribute [local instance] GlobalTheory.Cris.opModule GlobalTheory.Cris.isCentralScalar_kaehler GlobalTheory.Cris.isScalarTower_kaehler
namespace GlobalTheory.PDForm
theorem _root_.solution (I : Ideal R) (κ : DividedPowers I) (h : IsDPMorphism κ δ (algebraMap R B))
    (hJ : J ≤ I.map (algebraMap R B)) : rel R δ = ⊥ := by
  have hD := GlobalTheory.CrysConn.isDPDer_of_map h hJ (D R B)
  rw [rel, Ideal.span_eq_bot]
  rintro _ ⟨n, a, ha, rfl⟩
  rw [hD n a ha, sub_self, map_zero]
end GlobalTheory.PDForm
