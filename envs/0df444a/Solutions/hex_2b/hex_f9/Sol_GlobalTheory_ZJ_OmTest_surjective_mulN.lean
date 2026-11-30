-- Prove2me | solution 1 for GlobalTheory.ZJ.OmTest.surjective_mulN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:22.17507+00:00
-- url     : https://prove2.me/submissions/0d00cd69-c66a-44cf-a6d5-ec17149d37aa

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_de.hex_8a.Thm_GlobalTheory_ZJ_OmTest_comp_mulN
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace
namespace GlobalTheory.ZJ.OmTest
theorem _root_.solution {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsCommMonObj G] [GeometricallyIntegral G.hom]
    (n : ℕ) (ho : IsOpen (Set.range (ReciprocityTheory.ChartRestriction.G.Semi.mulN G n).left)) :
    Function.Surjective (ReciprocityTheory.ChartRestriction.G.Semi.mulN G n).left := by
  intro x
  let N := ReciprocityTheory.ChartRestriction.G.Semi.mulN G n
  let s := G.left.fromSpecResidueField x ≫ G.hom
  have : IsIntegral (pullback G.hom s) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback G.hom s)
  let X₀ : Over S := Over.mk s
  let T : Over S := Over.mk (pullback.snd G.hom s ≫ s)
  let x₀ : X₀ ⟶ G := Over.homMk (G.left.fromSpecResidueField x) rfl
  let y : T ⟶ G := Over.homMk (pullback.fst G.hom s) pullback.condition
  let q : T ⟶ X₀ := Over.homMk (pullback.snd G.hom s) rfl
  have sec : ∀ g : X₀ ⟶ G, ∃ σ : X₀ ⟶ T, σ ≫ y = g ∧ σ ≫ q = 𝟙 _ := fun g =>
    ⟨Over.homMk (pullback.lift g.left (𝟙 _) ((Over.w g).trans (Category.id_comp _).symm))
      (by
        change pullback.lift _ _ _ ≫ pullback.snd G.hom s ≫ s = s
        rw [pullback.lift_snd_assoc]
        exact Category.id_comp _),
      Over.OverMorphism.ext (pullback.lift_fst _ _ _), Over.OverMorphism.ext (pullback.lift_snd _ _ _)⟩
  have ne : ∀ (z : T ⟶ G) (σ : X₀ ⟶ T), σ ≫ z = 1 → (z.left ⁻¹' Set.range N.left).Nonempty := fun z σ h => by
    have e : (1 : X₀ ⟶ G) ≫ N = σ ≫ z := by rw [h, comp_mulN, one_pow]
    exact ⟨σ.left (IsLocalRing.closedPoint _), (1 : X₀ ⟶ G).left (IsLocalRing.closedPoint _),
      congrArg (fun g => g.left (IsLocalRing.closedPoint _)) e⟩
  let z : T ⟶ G := (q ≫ x₀) * y
  obtain ⟨σ₁, h₁, -⟩ := sec 1
  obtain ⟨σ₂, h₂, h₂'⟩ := sec x₀⁻¹
  have : IrreducibleSpace T.left := inferInstanceAs (IrreducibleSpace (pullback G.hom s :))
  obtain ⟨t, ⟨a₀, ha⟩, b₀, hb⟩ := nonempty_preirreducible_inter (ho.preimage y.left.continuous)
    (ho.preimage z.left.continuous) (ne y σ₁ h₁)
    (ne z σ₂ (by rw [MonObj.comp_mul, h₂, ← Category.assoc, h₂', Category.id_comp, mul_inv_cancel]))
  obtain ⟨p₁, -, e₁⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback N.left y.left) a₀ t ha
  obtain ⟨p₂, -, e₂⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback N.left z.left) b₀ t hb
  have hW := IsPullback.of_hasPullback (pullback.snd N.left y.left) (pullback.snd N.left z.left)
  obtain ⟨w, -, -⟩ := Scheme.exists_preimage_of_isPullback hW p₁ p₂ (e₁.trans e₂.symm)
  let r₀ := pullback.fst (pullback.snd N.left y.left) (pullback.snd N.left z.left) ≫ pullback.snd N.left y.left
  let W : Over S := Over.mk (r₀ ≫ T.hom)
  let r : W ⟶ T := Over.homMk r₀ rfl
  have lift : ∀ (u : T ⟶ G) (a : W.left ⟶ G.left), a ≫ N.left = r₀ ≫ u.left → ∃ a' : W ⟶ G, a' ^ n = r ≫ u :=
    fun u a h => ⟨Over.homMk a (by
      change a ≫ G.hom = r₀ ≫ T.hom
      rw [← Over.w N, ← Category.assoc, h, Category.assoc, Over.w u]),
      (comp_mulN _ n).symm.trans (Over.OverMorphism.ext h)⟩
  obtain ⟨a, ea⟩ := lift y (pullback.fst _ _ ≫ pullback.fst _ _) (by
    simp only [r₀]
    rw [Category.assoc, Category.assoc, pullback.condition (f := N.left) (g := y.left)])
  obtain ⟨b, eb⟩ := lift z (pullback.snd _ _ ≫ pullback.fst _ _) (by
    simp only [r₀]
    rw [hW.w, Category.assoc, Category.assoc, pullback.condition (f := N.left) (g := z.left)])
  have e : (b * a⁻¹) ≫ N = r ≫ q ≫ x₀ := by
    rw [comp_mulN, mul_pow, inv_pow, ea, eb, MonObj.comp_mul, mul_inv_cancel_right]
  refine ⟨(b * a⁻¹).left w, (congrArg (fun g => g.left w) e).trans ?_⟩
  exact Scheme.fromSpecResidueField_apply x _
end GlobalTheory.ZJ.OmTest
