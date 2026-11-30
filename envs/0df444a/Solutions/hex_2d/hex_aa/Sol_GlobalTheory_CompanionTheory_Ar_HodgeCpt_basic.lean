-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeCpt.basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:21.919228+00:00
-- url     : https://prove2.me/submissions/d09260a4-74a9-48c2-8ce8-93ee548d34d4

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Theorems.hex_e7.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_mem_abLocus_of_map
import Theorems.hex_e2.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_mem_range_jQ
import Theorems.hex_f3.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_mem_regAt_of_isIntegral
import Theorems.hex_af.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelHom_bijective
import Theorems.hex_90.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeBasic_labelEmb_injective
import Theorems.hex_1a.hex_8b.Thm_GlobalTheory_T_eigenspace_decomposition_internal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
namespace HodgeCpt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ)
    (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω)
    (𝔐 : HodgeCpt Y S y), Function.Injective β → 𝔐.Interior 𝔐.ξ ∧
      (∃ x : Sp Ω ⟶ Xo.XF c, 𝔐.ξ ≫ 𝔐.f = x ≫ Y.j) ∧ CharZero Ω ∧ Function.Injective 𝔐.emb ∧
      (∀ s, Module.finrank Ω (𝔐.Vgen s) = labelRk D s) ∧ (⨆ s, 𝔐.Vgen s) = ⊤ ∧ iSupIndep 𝔐.Vgen ∧
      ∀ s a (q : Cpt 𝔐.ξ), 𝔐.emb s a ∈ regAt 𝔐.ξ q := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 hβ
  classical
  have hcst : Function.Injective 𝔐.cst := 𝔐.cst.injective
  have hchar : CharZero Ω := charZero_of_injective_ringHom hcst

  let g₀ : O →+* 𝔐.Ω₀ := (Spec.preimage (𝔐.ξ₀ ≫ Y.s)).hom
  have hs : 𝔐.ξ₀ ≫ Y.s = spMap g₀ := by
    show _ = Spec.map (CommRingCat.ofHom (Spec.preimage (𝔐.ξ₀ ≫ Y.s)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hfn : 𝔐.ξ ≫ 𝔐.f = spMap 𝔐.fn ≫ 𝔐.ξ₀ := 𝔐.fn_over
  have hcomp : 𝔐.fn.comp g₀ = 𝔐.cst.comp β := by
    have h1 : spMap (𝔐.fn.comp g₀) = spMap (𝔐.cst.comp β) := by
      rw [← 𝔐.cst_over, ← Category.assoc, hfn, Category.assoc, hs]
      simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
    have h2 := Spec.map_injective h1
    exact congrArg CommRingCat.Hom.hom h2
  have hg : Function.Injective g₀ := by
    refine Function.Injective.of_comp (f := 𝔐.fn) ?_
    have : (𝔐.fn ∘ g₀) = 𝔐.cst ∘ β := congrArg DFunLike.coe hcomp
    rw [this]
    exact hcst.comp hβ

  have hw : (𝔐.ξ ≫ 𝔐.f) ≫ Y.s = spMap 𝔐.cst ≫ spMap β := by
    rw [Category.assoc, 𝔐.cst_over]
    simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  let g : Sp Ω ⟶ pullback Y.s (spMap β) := pullback.lift (𝔐.ξ ≫ 𝔐.f) (spMap 𝔐.cst) hw
  have hgf : g ≫ pullback.fst _ _ = 𝔐.ξ ≫ 𝔐.f := pullback.lift_fst _ _ _
  have hall : ∀ w : Sp Ω, pullback.fst Y.s (spMap β) (g w) = genPt 𝔐.ξ₀ := by
    intro w
    rw [← Scheme.Hom.comp_apply, hgf, hfn, Scheme.Hom.comp_apply]
    exact congrArg 𝔐.ξ₀ (Subsingleton.elim (α := PrimeSpectrum 𝔐.Ω₀) _ _)
  have hran : Set.range g ⊆ Set.range Y.jQ := by
    rintro _ ⟨w, rfl⟩
    exact HodgeBasic.mem_range_jQ Y hβ 𝔐.ξ₀ 𝔐.gen₀ g₀ hs hg _ (hall w)
  have := Y.jQ_open
  have hinj : Function.Injective 𝔐.emb := by
    intro s s' h
    refine HodgeBasic.labelEmb_injective c (RingHom.ext fun a => hcst ?_)
    exact congrArg (fun m : 𝓞 E →+* Ω => m a) h
  letI : Fintype (CMType H) := Fintype.ofFinite _
  have hcard : Fintype.card (CMType H ⊕ CMType H) = Module.finrank ℚ E := by
    rw [Fintype.card_of_bijective (HodgeBasic.labelHom_bijective H), Embeddings.card]
  have hint := GlobalTheory.T.eigenspace_decomposition_internal Ω 𝔐.Li E 𝔐.ρ (CMType H ⊕ CMType H) 𝔐.emb hinj hcard
  refine ⟨?_, ⟨IsOpenImmersion.lift Y.jQ g hran, ?_⟩, hchar, hinj, ?_, hint.submodule_iSup_eq_top,
    hint.submodule_iSupIndep, ?_⟩
  · refine HodgeBasic.mem_abLocus_of_map 𝔐.m.cart.1 ?_
    have hf : ∀ w : Sp Ω, pullback.fst Y.s (spMap β) (g w) = 𝔐.f (𝔐.ξ w) := by
      intro w
      rw [← Scheme.Hom.comp_apply, hgf, Scheme.Hom.comp_apply]
    have h2 : g (IsLocalRing.closedPoint Ω) ∈ pullback.fst Y.s (spMap β) ⁻¹' abLocus Y.t.G := by
      rw [Y.ab_gen]
      exact hran ⟨_, rfl⟩
    exact (congrArg (· ∈ abLocus Y.t.G) (hf (IsLocalRing.closedPoint Ω))).mp h2
  · rw [Model.j, ← Category.assoc, IsOpenImmersion.lift_fac, hgf]
  · intro s
    obtain ⟨U, hU, b, hb, hfr⟩ := 𝔐.vb s ⟨genPt 𝔐.ξ, specializes_rfl⟩ (Set.mem_univ _)
    have hli := (hfr ⟨genPt 𝔐.ξ, specializes_rfl⟩ (Set.mem_univ _) hU).1
    show Module.finrank Ω (eigSp 𝔐.ρ (𝔐.cst.comp (labelEmb c s))) = _
    rw [← hb, finrank_span_eq_card hli, Fintype.card_fin]
  · intro s a q
    refine HodgeBasic.mem_regAt_of_isIntegral 𝔐.tie.gen 𝔐.all 𝔐.normal q ?_
    exact (Algebra.IsIntegral.isIntegral (R := ℤ) a).map (𝔐.emb s).toIntAlgHom
end HodgeCpt
end GlobalTheory.CompanionTheory.Ar
