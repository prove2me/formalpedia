-- Prove2me | solution 1 for GlobalTheory.QuotientNorm.exists_affine_cover_of_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:38.99216+00:00
-- url     : https://prove2.me/submissions/1681b564-ad73-4ffa-866a-e043b8e33f7c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulApplyEqOfEqOnInvariants
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAffineCoverOfQuotient
import Theorems.hex_47.hex_5f.Thm_GlobalTheory_QuotientNorm_exists_lb_of_cocycle
import Theorems.hex_14.hex_27.Thm_GlobalTheory_QuotientNorm_eq_of_gs
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_QuotientNorm_exists_norm
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_da.hex_f9.Thm_GlobalTheory_AmpleSpan_exists_isRatio
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_9d.hex_cb.Thm_GlobalTheory_aut_map_mul_apply
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull
import Theorems.hex_28.hex_28.Thm_GlobalTheory_quotient_isIntegral_surjective_orbits
import Theorems.hex_a2.hex_b8.Thm_P2M_GlobalTheory_AmpleSpan_gs_one__c0167bb8e13b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory GlobalTheory.QuotientNorm
open TopologicalSpace
variable {G : Type} [Group G] {X Y : Scheme.{0}} {ρ : G →* Aut X} {π : X ⟶ Y}
namespace GlobalTheory.QuotientNorm
theorem _root_.solution :
    ∀ (Γ : Type) [Group Γ] [Finite Γ] (X X' : Scheme.{0}) (ρ : Γ →* Aut X) (π : X ⟶ X'), (IsAffineHom π ∧ (∀ g, (ρ g).hom ≫ π = π) ∧ ∀ V : X'.Opens, Function.Injective (π.app V).hom ∧ ∀ f : Γ(X, π ⁻¹ᵁ V), (∀ g (h : π ⁻¹ᵁ V ≤ (ρ g).hom ⁻¹ᵁ (π ⁻¹ᵁ V)), ((ρ g).hom.appLE _ _ h).hom f = f) → f ∈ Set.range (π.app V).hom) → X.IsSeparated → ∀ (L : LB X) (n : ℕ) (σ : Fin n → LB.Sec L), L.IsLB → (∀ i, IsAffineOpen (Out.nonzeroLocus (σ i))) → (∀ x : X, ∃ i, ∀ g, (ρ g).hom x ∈ Out.nonzeroLocus (σ i)) → (∃ (L : LB X') (n : ℕ) (σ : Fin n → LB.Sec L), L.IsLB ∧ (∀ i, IsAffineOpen (Out.nonzeroLocus (σ i))) ∧ ⨆ i, Out.nonzeroLocus (σ i) = ⊤) := by
  rintro G _ _ X Y ρ π H _ L n σ - haff hcov
  classical
  have := Fintype.ofFinite G
  obtain ⟨-, hsurj, -, -, hst⟩ := quotient_isIntegral_surjective_orbits G X Y ρ π H
  have h : IsAffineQuotient ρ π :=
    ⟨H.2.1, H.1, fun W => (H.2.2 W).1, fun W s hs => (H.2.2 W).2 s fun g _ => (hs g).2⟩
  let W : Fin n → X.Opens := fun i => ⨅ g, (ρ g).hom ⁻¹ᵁ Out.nonzeroLocus (σ i)
  have hW (i x) : x ∈ W i ↔ ∀ g, (ρ g).hom x ∈ Out.nonzeroLocus (σ i) := by
    change x ∈ ((W i : X.Opens) : Set X) ↔ _
    simp only [W, Opens.coe_iInf, Set.mem_iInter]
    rfl
  choose V hV using fun i => hst (W i) fun k => by
    ext x
    change (ρ k).hom x ∈ W i ↔ x ∈ W i
    simp only [hW, ← aut_map_mul_apply]
    exact ⟨fun e g => by simpa using e (g * k⁻¹), fun e g => e _⟩
  have hm (i x) : π x ∈ V i ↔ ∀ g, (ρ g).hom x ∈ Out.nonzeroLocus (σ i) := by
    rw [← hW, ← hV]; rfl
  choose r hr using fun i j => AmpleSpan.exists_isRatio (σ j) (σ i)
  choose a ha using fun i j => exists_norm h (W := V i) (D := Out.nonzeroLocus (σ i)) (fun g x hx => (hm i x).1 hx g) (r i j)
  have top : ⨆ i, V i = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨x, rfl⟩ := π.surjective y
    obtain ⟨i, hi⟩ := hcov x
    exact Opens.mem_iSup.2 ⟨i, (hm i x).2 hi⟩
  have hc (i j k) (f : X ⟶ X) (x : X) (hi : f x ∈ Out.nonzeroLocus (σ i)) (hj : f x ∈ Out.nonzeroLocus (σ j)) :
      gs f x _ (r i k) = gs f x _ (r i j) * gs f x _ (r j k) := by
    obtain ⟨l, hl⟩ := exists_chart_of_mem_nonzeroLocus hi
    refine ((mem_nonzeroLocus_iff_pull _ f x hl).1 hi).mul_right_cancel ?_
    rw [← (hr i k).gs f x hi hl, (hr j k).gs f x hj hl, (hr i j).gs f x hi hl]
    ring
  obtain ⟨L', σ', hL', hσ'⟩ := exists_lb_of_cocycle V top a
    (fun i => eq_of_gs h fun x hx => by
      rw [ha i i x hx, AmpleSpan.gs_one' _ _ _ hx]
      refine Finset.prod_eq_one fun g _ => ?_
      have hi := (hm i x).1 hx g
      obtain ⟨l, hl⟩ := exists_chart_of_mem_nonzeroLocus hi
      refine ((mem_nonzeroLocus_iff_pull _ _ x hl).1 hi).mul_right_cancel ?_
      rw [← (hr i i).gs _ x hi hl, _root_.one_mul])
    (fun i j y hy => by
      obtain ⟨x, rfl⟩ := π.surjective y
      have hx : π x ∈ V i := Y.basicOpen_le _ hy
      have u := (LBGerm.isUnit_gs_iff π x _ hx _).2 hy
      rw [ha i j x hx, IsUnit.prod_univ_iff] at u
      refine (hm j x).2 fun g => ?_
      have := (LBGerm.isUnit_gs_iff _ x _ ((hm i x).1 hx g) _).1 (u g)
      rw [(hr i j).basicOpen] at this
      exact this.2)
    (fun i j k => eq_of_gs h fun x hx => by
      rw [gs_res _ x _ hx, gs_mul _ x _ hx, gs_res _ x _ hx, gs_res _ x _ hx, ha i k x hx.1, ha i j x hx.1,
        ha j k x hx.2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun g _ => hc i j k _ x ((hm i x).1 hx.1 g) ((hm j x).1 hx.2 g))
  refine ⟨L', n, σ', hL', fun i => ?_, by simp only [hσ', top]⟩
  rw [hσ']
  refine h.isAffineOpen_of_preimage ?_
  rw [hV]
  exact IsAffineOpen.iInf fun g => (haff i).preimage (show X ≅ X from ρ g).hom
end GlobalTheory.QuotientNorm
