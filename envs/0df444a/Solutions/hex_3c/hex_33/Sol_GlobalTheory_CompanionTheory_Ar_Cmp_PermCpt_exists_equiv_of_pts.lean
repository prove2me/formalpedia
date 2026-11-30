-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_equiv_of_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:40:01.409124+00:00
-- url     : https://prove2.me/submissions/65d4b281-7615-45e0-9a08-7ebb38ae389a

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
theorem _root_.solution {X : Scheme.{0}} {K₁ K₂ : Type} [Field K₁] [Field K₂] (x₁ : Sp K₁ ⟶ X) (x₂ : Sp K₂ ⟶ X)
    (h : genPt x₁ = genPt x₂) (b₁ : Function.Bijective (Scheme.stalkClosedPointTo x₁).hom)
    (b₂ : Function.Bijective (Scheme.stalkClosedPointTo x₂).hom) :
    ∃ ψ : K₂ ≃+* K₁, spMap ψ.toRingHom ≫ x₂ = x₁ := by
  have key : ∀ p, genPt x₁ = p → ∃ a : X.presheaf.stalk p ⟶ CommRingCat.of K₁,
      Function.Bijective a.hom ∧ Spec.map a ≫ X.fromSpecStalk p = x₁ := by
    rintro _ rfl
    exact ⟨_, b₁, Scheme.Spec_stalkClosedPointTo_fromSpecStalk x₁⟩
  obtain ⟨a, ha, ea⟩ := key _ h
  let e₁ := RingEquiv.ofBijective a.hom ha
  let e₂ := RingEquiv.ofBijective (Scheme.stalkClosedPointTo x₂).hom b₂
  refine ⟨e₂.symm.trans e₁, ?_⟩
  have e : Scheme.stalkClosedPointTo x₂ ≫ CommRingCat.ofHom (e₂.symm.trans e₁).toRingHom = a := by
    ext t
    show e₁ (e₂.symm (e₂ t)) = a.hom t
    rw [RingEquiv.symm_apply_apply]
    rfl
  calc spMap (e₂.symm.trans e₁).toRingHom ≫ x₂
      = spMap (e₂.symm.trans e₁).toRingHom ≫ Spec.map (Scheme.stalkClosedPointTo x₂) ≫
          X.fromSpecStalk (genPt x₂) := by
        rw [show Spec.map (Scheme.stalkClosedPointTo x₂) ≫ X.fromSpecStalk (genPt x₂) = x₂ from
          Scheme.Spec_stalkClosedPointTo_fromSpecStalk x₂]
    _ = Spec.map a ≫ X.fromSpecStalk (genPt x₂) := by
        refine Eq.trans ?_ (congrArg (· ≫ X.fromSpecStalk (genPt x₂)) (congrArg Spec.map e))
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.fromSpecStalk (genPt x₂)) (Spec.map_comp _ _).symm)
    _ = x₁ := ea
end GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
