-- Prove2me | solution 1 for GlobalTheory.NoethLiftObj.exists_noeth_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:28:46.658481+00:00
-- url     : https://prove2.me/submissions/f967aca0-3797-437f-918f-83157312c956

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
import Theorems.hex_ed.hex_ca.Thm_GlobalTheory_NoethLiftObj_exists_frame
import Theorems.hex_c8.hex_63.Thm_GlobalTheory_NoethLiftObj_exists_descent
import Theorems.hex_c0.hex_b5.Thm_GlobalTheory_NoethLiftObj_exists_factor
import Theorems.hex_ca.hex_06.Thm_GlobalTheory_NoethLiftObj_bc_facts
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_b9.hex_12.Thm_GlobalTheory_T_abelianScheme_descends_to_finitelyGenerated_subring
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published
  GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NoethLiftObj
namespace GlobalTheory.NoethLiftObj
theorem _root_.solution (P : AbelianDeRham) {R : Type} [CommRing R] {g : ℕ} (A : Over (Sp R)) [GrpObj A]
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) (e : HdR A →ₗ[R] HdR A) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsNoetherianRing S) (σ : S →+* R) (B : Over (Sp S)) (_ : GrpObj B)
      (φ : A.left ⟶ B.left) (h : IsGrpPullback A B (spMap σ) φ) (e₁ : HdR B →ₗ[S] HdR B),
      Function.Injective σ ∧ IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧
      ∀ (x : HdR B) (x' : HdR A), (∀ c, x' ((redMor h).pull c) = σ (x c)) →
        ∀ c, e x' ((redMor h).pull c) = σ (e₁ x c) := by
  obtain ⟨S, B, _, φ, -, hS, hB, hgB, h⟩ := GlobalTheory.T.abelianScheme_descends_to_finitelyGenerated_subring R g A ∅ hA hg
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨hf, hp, -⟩ := P.1.prim hB hgB
  obtain ⟨n, p, l, hpl⟩ := exists_frame (S := S) (P := primDR B)
  obtain ⟨b₁, b₂, -⟩ := bc_facts P h hB hgB
  choose l' hl using fun i ↦ b₂ (l i)
  let a : Fin n × Fin n → R := fun ij ↦ e (l' ij.1) ((redMor h).pull (p ij.2))
  let T := Algebra.adjoin S (Set.range a)
  haveI : Algebra.FiniteType S T := Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing S T
  obtain ⟨C, _, ψ, χ, h₀, h₁, hc, hC, hgC⟩ := exists_factor (f := spMap (algebraMap S T))
    (k := spMap T.val.toRingHom) h (Cris.spMap_comp _ _).symm hB hgB
  obtain ⟨c₁, c₂, -⟩ := bc_facts P h₀ hB hgB
  obtain ⟨e₁, he₁⟩ := exists_descent (τ := algebraMap S T) (σ₁ := T.val.toRingHom) (fun _ ↦ rfl) hpl _ b₁ hl e
    (fun i j ↦ ⟨a (i, j), Algebra.subset_adjoin ⟨_, rfl⟩⟩) (fun _ _ ↦ rfl) _ c₁ c₂ (redMor h₁).pull
    (GrpMor.pull_pull _ _ _ (fun _ ↦ rfl) hc)
  exact ⟨T, inferInstance, inferInstance, _, C, inferInstance, χ, h₁, e₁, Subtype.val_injective, hC, hgC, he₁⟩
end GlobalTheory.NoethLiftObj
