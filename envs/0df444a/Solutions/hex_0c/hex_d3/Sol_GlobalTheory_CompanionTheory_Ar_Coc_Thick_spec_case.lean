-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Coc.Thick.spec_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:22:36.845304+00:00
-- url     : https://prove2.me/submissions/fcd92bf9-80bd-489a-8130-61c19131eef4

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
import Theorems.hex_45.hex_9a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Coc_spMap_to__63be8b293e1d
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Thick
variable {k A J : Type} [CommRing k] [CommRing A] [CommRing J] [Algebra k A] [Algebra k J]
  {I : Type} [Fintype I] (b : Module.Basis I k J)
open TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
theorem _root_.solution {Y : Scheme.{0}} (p : Y ⟶ Sp A) (q : Y ⟶ Sp J)
    (sq : IsPullback p q (spMap (algebraMap k A)) (spMap (algebraMap k J))) (f : Γ(Y, ⊤)) :
    ∃! c : I → A, f = ∑ i, p.appTop.hom (toΓ A (c i)) * q.appTop.hom (toΓ J (b i)) := by
  classical
  let e : Y ≅ Sp (A ⊗[k] J) := sq.isoPullback ≪≫ pullbackSpecIso k A J
  have ep : e.hom ≫ spMap (Algebra.TensorProduct.includeLeftRingHom) = p := by
    simp [e]
  have eq' : e.hom ≫ spMap ((Algebra.TensorProduct.includeRight : J →ₐ[k] A ⊗[k] J) : J →+* A ⊗[k] J) = q := by
    simp [e]
  let Φ : A ⊗[k] J →+* Γ(Y, ⊤) := e.hom.appTop.hom.comp (toΓ _)
  haveI : IsIso e.hom.appTop := inferInstanceAs (IsIso (e.hom.app ⊤))
  have hΦ : Function.Bijective Φ :=
    (ConcreteCategory.bijective_of_isIso e.hom.appTop).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[k] J))).inv)
  have hl : ∀ a, p.appTop.hom (toΓ A a) = Φ (a ⊗ₜ 1) := by
    intro a
    rw [← ep, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, spMap_toΓ]
    rfl
  have hr : ∀ j, q.appTop.hom (toΓ J j) = Φ (1 ⊗ₜ j) := by
    intro a
    rw [← eq', Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, spMap_toΓ]
    rfl
  let B := Algebra.TensorProduct.basis A b
  have key : ∀ c : I → A, ∑ i, p.appTop.hom (toΓ A (c i)) * q.appTop.hom (toΓ J (b i)) = Φ (∑ i, c i • B i) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hl, hr, ← map_mul, Algebra.TensorProduct.basis_apply]
    simp [B, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']
  obtain ⟨w, rfl⟩ := hΦ.2 f
  refine ⟨fun i => B.repr w i, ?_, fun c hc => ?_⟩
  · show Φ w = ∑ i, p.appTop.hom (toΓ A (B.repr w i)) * q.appTop.hom (toΓ J (b i))
    rw [key, B.sum_repr]
  · have hc' : Φ w = _ := hc
    rw [key] at hc'
    have h := hΦ.1 hc'
    funext i
    rw [h]
    exact (congrFun (B.repr_sum_self c) i).symm
end GlobalTheory.CompanionTheory.Ar.Coc.Thick
