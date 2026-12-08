-- Prove2me | solution 2 for GlobalTheory.LevActs.exists_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:01:09.381094+00:00
-- url     : https://prove2.me/submissions/f90e6391-c9c5-48b2-ae14-9f9aef4714bc

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_LevActs_eta_congr
import Theorems.hex_ab.hex_32.Thm_GlobalTheory_LevActs_exists_end
import Theorems.hex_c3.hex_df.Thm_GlobalTheory_LevActs_comp_eq_id
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_exists_sim_of_aut_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H}
namespace GlobalTheory.LevActs
theorem _root_.solution (hL : Out.Laws) (hD : 1 ≤ D.p + D.q) {l : Level H} (hA : l.A = 1) (Xo : Moduli D l)
    (g : D.La →ₗ[𝓞 E] D.La)
    (hg : ∀ x, g x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La) → x ∈ l.Mb • (⊤ : Submodule (𝓞 E) D.La)) :
    ∃ (e : Xo.X ≅ Xo.X) (ν : SABMap Xo.univ.t Xo.univ.t e.hom), e.hom ≫ Xo.s = Xo.s ∧
      ∀ a, (Xo.univ.eta (g a)).left ≫ ν.φ = e.hom ≫ (Xo.univ.eta a).left := by
  have hM : 0 < l.M := by have := l.three_le; omega
  obtain ⟨ω, hω, -⟩ := exists_sim_of_aut_mod E H D l 1 g hD one_pos (Nat.coprime_one_left _) hg
  obtain ⟨ω', hω'⟩ := (SimAlg.sim_group E H D hD).2.2.2 ω
  obtain ⟨f, ν, hf, h⟩ := exists_end hD hA Xo ω
  obtain ⟨f', ν', hf', h'⟩ := exists_end hD hA Xo ω'
  refine ⟨⟨f, f', comp_eq_id hL hA Xo ν ν' hf hf' h h' fun a => ((hω' _ hM).1 a).2,
    comp_eq_id hL hA Xo ν' ν hf' hf h' h fun a => ((hω' _ hM).1 a).1⟩, ν, hf, fun a => ?_⟩
  rw [← eta_congr _ (hω a)]
  exact h a
end GlobalTheory.LevActs
