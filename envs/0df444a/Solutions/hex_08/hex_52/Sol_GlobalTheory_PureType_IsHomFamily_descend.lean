-- Prove2me | solution 1 for GlobalTheory.PureType.IsHomFamily.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:33:42.999456+00:00
-- url     : https://prove2.me/submissions/806c635b-9054-482e-80c9-20da94e1b54e

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Theorems.hex_ea.hex_00.Thm_GlobalTheory_ExtUnique_isMonHom_of_isGrpPullback
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ExtUnique_over_hom_ext_of_isPullback
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_b2.hex_3b.Thm_GlobalTheory_LieCombBaseChange_dualMap_epsScale
import Theorems.hex_7d.hex_d8.Thm_GlobalTheory_Spread_tangent_ext
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureType
namespace IsHomFamily
theorem _root_.solution {D : Datum H} {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}
    (hf : Function.Injective f) {t : SAB H (Sp R)} {t' : SAB H (Sp R')} {n : t'.G.left ⟶ t.G.left}
    (hn : IsGrpPullback t'.G t.G (spMap f) n) (hact : ∀ a, (t'.act.act a).left ≫ n = n ≫ (t.act.act a).left)
    {B : Over (Sp R)} {B' : Over (Sp R')} [GrpObj B] [GrpObj B'] [Flat B.hom] {β : B'.left ⟶ B.left}
    (hβ : IsGrpPullback B' B (spMap f) β) {M : LB B.left} {M' : LB B'.left} {v : epsR R ⟶ B} {v' : epsR R' ⟶ B'}
    (hv : v'.left ≫ β = spMap (Chart.dualMapR f) ≫ v.left) {L : Submodule (𝓞 E) D.La} {ρ : R} {S S' T : Set L}
    {φ' : L → (B' ⟶ t'.G)} (h : IsHomFamily t' B' M' v' L (f ρ) S' φ') (hT : AddSubgroup.closure T = ⊤) (hS : S ⊆ T)
    (hd : ∀ a ∈ T, ∃ ψ : B ⟶ t.G, (φ' a).left ≫ n = β ≫ ψ.left ∧ ∃ N : ℕ, 1 ≤ N ∧
      LBIso (lbPow (t.PP.L.pull ψ.left) N) (lbPow M (N * (D.EF (H.w0 • (a : D.La)) a).natAbs))) :
    ∃ φ : L → (B ⟶ t.G), (∀ a, (φ' a).left ≫ n = β ≫ (φ a).left) ∧ IsHomFamily t B M v L ρ S φ := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h
  have := ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective (CommRingCat.ofHom f) hf
  have := t.semi.separated
  let U : Over.mk (B'.hom ≫ spMap f) ⟶ B := Over.homMk β hβ.1.w
  let π := pushHom hn B'
  let α : (B ⟶ t.G) →* (Over.mk (B'.hom ≫ spMap f) ⟶ t.G) := preHom U
  have key : ∀ {x : B' ⟶ t'.G} {y : B ⟶ t.G}, α y = π x ↔ x.left ≫ n = β ≫ y.left :=
    ⟨fun e => (congrArg (fun z => z.left) e).symm, fun e => Over.OverMorphism.ext e.symm⟩
  have inj : Function.Injective α := fun x y e =>
    ExtUnique.over_hom_ext_of_isPullback hβ.1 (congrArg (fun z => z.left) e)
  have h0 : φ' 0 = 1 := mul_eq_left.1 ((h₂ 0 0).symm.trans (by rw [add_zero]))
  have all : ∀ a, π (φ' a) ∈ α.range := fun a => by
    induction (hT.ge trivial : a ∈ AddSubgroup.closure T) using AddSubgroup.closure_induction with
    | mem a ha => obtain ⟨ψ, e, -⟩ := hd a ha; exact ⟨ψ, key.2 e⟩
    | zero => rw [h0, map_one]; exact one_mem _
    | add a b _ _ ha hb => rw [h₂, map_mul]; exact mul_mem ha hb
    | neg a _ ha =>
      rw [eq_inv_of_mul_eq_one_left ((h₂ (-a) a).symm.trans (by rw [neg_add_cancel, h0])), map_inv]
      exact inv_mem ha
  choose φ hφ using all
  have hφ' := fun a => key.1 (hφ a)
  refine ⟨φ, hφ', fun a => ?_, fun a b => inj ?_, fun s a => inj ?_, fun a => ?_, fun a ha => ?_⟩
  · have := h₁ a
    exact ExtUnique.isMonHom_of_isGrpPullback hβ hn (φ' a) (φ a) (hφ' a)
  · rw [map_mul, hφ, hφ, hφ, h₂, map_mul]
  · rw [hφ]
    refine (key.2 ?_).symm
    rw [h₃, Over.comp_left, Over.comp_left, Category.assoc, hact, reassoc_of% hφ' a]
  · obtain ⟨u, hu, hw⟩ := h₄ a
    have e : (v' ≫ φ' a ≫ t'.act.act H.rt).left = spMap (epsScaleR (f ρ)) ≫ (v' ≫ φ' a).left := by
      rw [hw]; simpa using hu 0
    refine ⟨![CMCurveTest.scaleVec ρ (v ≫ φ a)], fun j => by fin_cases j; rfl, ?_⟩
    have e' : v ≫ φ a ≫ t.act.act H.rt = CMCurveTest.scaleVec ρ (v ≫ φ a) := by
      refine Over.OverMorphism.ext (Spread.tangent_ext f hf t.G.hom ((Over.w _).trans (Over.w _).symm) ?_)
      change _ ≫ v.left ≫ (φ a).left ≫ (t.act.act H.rt).left = _ ≫ spMap (epsScaleR ρ) ≫ v.left ≫ (φ a).left
      have e₂ : v'.left ≫ (φ' a).left ≫ (t'.act.act H.rt).left = spMap (epsScaleR (f ρ)) ≫ v'.left ≫ (φ' a).left := e
      rw [reassoc_of% LieCombBaseChange.dualMap_epsScale f ρ, ← reassoc_of% hv, ← reassoc_of% hv, ← hφ',
        ← reassoc_of% hφ' a, ← hact, reassoc_of% e₂]
    simpa using e'
  · obtain ⟨ψ, e, hN⟩ := hd a (hS ha)
    rwa [inj ((hφ a).trans (key.2 e).symm)]
end IsHomFamily
end GlobalTheory.PureType
