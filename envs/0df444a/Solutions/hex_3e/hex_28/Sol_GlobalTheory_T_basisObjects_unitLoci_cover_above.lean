-- Prove2me | solution 1 for GlobalTheory.T.basisObjects_unitLoci_cover_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T21:02:50.446129+00:00
-- url     : https://prove2.me/submissions/de24c520-03e8-4d9d-8e58-a2d57edd91cf

import Mathlib
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisObjectsUnitLociCoverAbove
import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingH1InvertingMorphisms
import Definitions.hex_9b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationOfData
import Definitions.hex_ca.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitMpOmjExtIff
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovBy
import Definitions.hex_c8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCocycleCoboundaryCommaLocalBasis
import Definitions.hex_ce.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueCommaOfBasis
import Definitions.hex_b4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfUpwardFamilyStandardCoverStatement
import Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedSectionUpwardFamilyStandardCoverStatement
import Definitions.hex_8a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCocycleUpwardFamilyIsCoboundaryStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCocycleInvertibleLocusIsCoboundaryStatement
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsInvertibleLocusOfBasisFunctorStatement
import Definitions.hex_9a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisObjectsUnitLociCoverAboveStatement
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_CatCoh_Desc_VandermondeTwoBasis_covBy_unit_above


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory.CatCoh GlobalTheory.CechDR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] {C' : Type} [Category.{0} C'] (F : C ⥤ CommAlgCat.{0} R) (G : C' ⥤ C), [Quiver.IsThin C] → [Quiver.IsThin C'] → Desc.HasLoc F → (∀ T : C, ∃ (n : ℕ) (b : Fin n → F.obj T), Ideal.span (Set.range b) = ⊤ ∧ ∀ (i : Fin n) (S : C) (u : T ⟶ S), IsUnit (mp F u (b i)) → ∃ (t : C') (v : T ⟶ G.obj t) (w : G.obj t ⟶ S), v ≫ w = u) → (∀ (t₁ t₂ : C') (S : C), (G.obj t₁ ⟶ S) → (G.obj t₂ ⟶ S) → ∃ (n : ℕ) (b : Fin n → F.obj S), Ideal.span (Set.range b) = ⊤ ∧ ∀ (i : Fin n) (S' : C) (u : S ⟶ S'), IsUnit (mp F u (b i)) → ∃ t₃, Nonempty (t₁ ⟶ t₃) ∧ Nonempty (t₂ ⟶ t₃) ∧ Nonempty (G.obj t₃ ⟶ S')) → ∀ (T : C) (n : ℕ) (d : Fin n → F.obj T), Ideal.span (Set.range d) = ⊤ → ∀ (t : C') (u : T ⟶ G.obj t), Desc.VandermondeTwoBasis.CovBy F (fun S ↦ ∃ (t' : C') (a : t ⟶ t'), (∃ i, IsUnit (mp F (u ≫ G.map a) (d i))) ∧ Nonempty (G.obj t' ⟶ S)) (G.obj t) := by
  first | exact @GlobalTheory.CatCoh.Desc.VandermondeTwoBasis.covBy_unit_above | exact GlobalTheory.CatCoh.Desc.VandermondeTwoBasis.covBy_unit_above | (intros; apply GlobalTheory.CatCoh.Desc.VandermondeTwoBasis.covBy_unit_above <;> assumption)
end _root_.GlobalTheory.T
