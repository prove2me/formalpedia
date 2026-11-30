-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:35.227488+00:00
-- url     : https://prove2.me/submissions/a8d5be3c-5326-49c4-8073-9ca28a34e071

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_74.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_surjectiveOnStalks_spMap
import Theorems.hex_72.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_isEmbedding_fst
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_bijective_of_comp
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_nogen
import Theorems.hex_05.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_mem_of_dense_of_maximal
import Theorems.hex_09.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_noetherianSpace_pullback
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7f.hex_25.Thm_GlobalTheory_OneArcCompare_mono_spMap_iff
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
theorem _root_.solution {X : Scheme.{0}} {O F : Type} [CommRing O] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (s : X ⟶ Sp O) (hs : IsProjOver s) (β : O →+* F) (hβ : Mono (spMap β))
    {W : Scheme.{0}} (jQ : W ⟶ pullback s (spMap β)) [IsOpenImmersion jQ] (hd : Dense (Set.range jQ))
    {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] (ξ₀ : Sp Ω₀ ⟶ X) (h₀ : IsCptGen ξ₀) (fn : Ω₀ →+* Ω) (cst : F →+* Ω)
    (hover : spMap fn ≫ ξ₀ ≫ s = spMap (cst.comp β)) :
    ∃ x : Sp Ω₀ ⟶ W, x ≫ jQ ≫ pullback.fst _ _ = ξ₀ ∧ spMap fn ≫ x ≫ jQ ≫ pullback.snd _ _ = spMap cst ∧
      Function.Bijective (Scheme.stalkClosedPointTo x).hom := by
  have hsurj := surjectiveOnStalks_spMap β hβ
  have hgen := (GlobalTheory.OneArcCompare.mono_spMap_iff β).1 hβ
  let g : O →+* Ω₀ := (Spec.preimage (ξ₀ ≫ s)).hom
  have hs' : ξ₀ ≫ s = spMap g := by
    show _ = Spec.map (CommRingCat.ofHom (Spec.preimage (ξ₀ ≫ s)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hcomp : fn.comp g = cst.comp β := by
    have h1 : spMap (fn.comp g) = spMap (cst.comp β) := by
      rw [← hover, hs']
      simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  have hc : ∀ t, fn (g t) = cst (β t) := fun t => RingHom.congr_fun hcomp t
  have hr : ∀ u, cst u ∈ fn.range := by
    intro u
    obtain ⟨p, q, hq, e⟩ := hgen u
    have hq' : cst (β q) ≠ 0 := fun h0 => hq (cst.injective (by rw [h0, map_zero]))
    refine ⟨g p / g q, ?_⟩
    rw [map_div₀, hc, hc, ← e, map_mul, mul_div_cancel_right₀ _ hq']
  let eq : Ω₀ ≃+* fn.range := RingEquiv.ofBijective fn.rangeRestrict
    ⟨fun a b hab => fn.injective (congrArg Subtype.val hab), fn.rangeRestrict_surjective⟩
  let γ : F →+* Ω₀ := eq.symm.toRingHom.comp (cst.codRestrict fn.range hr)
  have hγ : ∀ u, fn (γ u) = cst u := fun u =>
    congrArg Subtype.val (eq.apply_symm_apply (cst.codRestrict fn.range hr u))
  have hγg : γ.comp β = g := RingHom.ext fun t => fn.injective (by
    show fn (γ (β t)) = fn (g t)
    rw [hγ, hc])
  have hγc : fn.comp γ = cst := RingHom.ext hγ
  let w : Sp Ω₀ ⟶ pullback s (spMap β) := pullback.lift ξ₀ (spMap γ) (by
    rw [hs', ← hγg]
    simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp])
  have hwf : w ≫ pullback.fst _ _ = ξ₀ := pullback.lift_fst _ _ _
  have hws : w ≫ pullback.snd _ _ = spMap γ := pullback.lift_snd _ _ _
  have hemb := isEmbedding_fst s β
  have hnoeth := HodgeBasic.noetherianSpace_pullback hs β
  have hran : Set.range w ⊆ Set.range jQ := by
    rintro _ ⟨t, rfl⟩
    have hfw : pullback.fst s (spMap β) (w t) = genPt ξ₀ := by
      rw [← Scheme.Hom.comp_apply, hwf]
      exact congrArg ξ₀ (Subsingleton.elim (α := PrimeSpectrum Ω₀) _ _)
    refine HodgeBasic.mem_of_dense_of_maximal jQ.isOpenEmbedding.isOpen_range hd fun y' h' => ?_
    have h2 : pullback.fst s (spMap β) y' ⤳ genPt ξ₀ := hfw ▸ h'.map (pullback.fst s (spMap β)).continuous
    exact hemb.injective ((GlobalTheory.CompanionTheory.Ar.CptInh.nogen ξ₀ h₀ _ h2).trans hfw.symm)
  have hfac : IsOpenImmersion.lift jQ w hran ≫ jQ = w := IsOpenImmersion.lift_fac _ _ _
  have e₁ : IsOpenImmersion.lift jQ w hran ≫ jQ ≫ pullback.fst _ _ = ξ₀ := by
    rw [reassoc_of% hfac, hwf]
  refine ⟨IsOpenImmersion.lift jQ w hran, e₁, ?_, ?_⟩
  · rw [reassoc_of% hfac, hws, ← hγc]
    simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  · have hfs : SurjectiveOnStalks (pullback.fst s (spMap β)) :=
      MorphismProperty.of_isPullback (P := @SurjectiveOnStalks) (IsPullback.of_hasPullback s (spMap β)).flip hsurj
    refine bijective_of_comp (jQ ≫ pullback.fst _ _) _ ?_
    rw [e₁]
    exact h₀.bij
end GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
