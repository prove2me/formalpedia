-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__gram_up_fc8b66609c40
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:27.89049+00:00
-- url     : https://prove2.me/submissions/35c2b3b9-3307-4b18-8669-c67c4973440e

import Mathlib
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_a5.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenOfUnit
import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Theorems.hex_d0.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_tan_of_valAt
import Theorems.hex_6c.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_val_sum
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_HodgePull_gram_comb
import Theorems.hex_48.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_HodgePull_hodgeInnerProduct_unique
import Theorems.hex_ca.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_HodgePull_value_pull
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_T_hodge_inner_product_pullback_unique
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_65.hex_62.Thm_P2M_LevelTowerAlt_Comparison__val_unique_804a6199c814
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X} {t' : SAB H X'}
  {f : X' ⟶ X} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {i : Ω →+* Ω'}
  {Li Li' : Type} [AddCommGroup Li] [Module Ω Li] [AddCommGroup Li'] [Module Ω' Li']
theorem solution (m : SABMap t' t f) (hξ : IsCptGen ξ) (hξ' : IsCptGen ξ') (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f i)
    (M : LieModel t.G ξ Li) (M' : LieModel t'.G ξ' Li') (j : Li →+ Li')
    (hpt : ∀ e, (M'.pt (j e)).left ≫ m.φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left)
    (z : Sp ℂ ⟶ X') (hq : genPt ξ' ⤳ centre z) (hp : genPt ξ ⤳ f (centre z)) :
    ∃ φ : regAt ξ' ⟨centre z, hq⟩ →+* ℂ, (∀ a : regAt ξ' ⟨centre z, hq⟩, ValAt ξ' z (a : Ω') (φ a)) ∧
      ∀ (r : ℕ) (b : Fin r → Li) (Γ : Matrix (Fin r) (Fin r) ℂ) (b' : Fin r → Li')
        (P : Matrix (Fin r) (Fin r) (regAt ξ' ⟨centre z, hq⟩)), M.GramAt t.PP.L (z ≫ f) b Γ →
        (∀ k, b' k = ∑ l, (P l k : Ω') • j (b l)) → M'.GramAt t'.PP.L z b' ((P.map φ)ᴴ * Γ * P.map φ) := by
  classical
  set p' : Cpt ξ' := ⟨centre z, hq⟩ with hp'
  obtain ⟨Vz, _, _, ⟨MR⟩⟩ := lieModel_exists X' t'.G ℂ z
  obtain ⟨ev, hev1, hev2, -⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring X' t'.G Ω' ξ' Li' M' ℂ z hq Vz MR hξ' t'.semi.smooth
  let eA : X'.presheaf.stalk p'.1 ≃+* regAt ξ' p' :=
    RingEquiv.ofBijective (genMap ξ' p').rangeRestrict ⟨fun a b e => hξ'.inj p' (congrArg Subtype.val e),
      (genMap ξ' p').rangeRestrict_surjective⟩
  let φ : regAt ξ' p' →+* ℂ := (Scheme.stalkClosedPointTo z).hom.comp (eA.symm : regAt ξ' p' →+* X'.presheaf.stalk p'.1)
  have hφ : ∀ a : regAt ξ' p', ValAt ξ' z (a : Ω') (φ a) := fun a =>
    ⟨hq, eA.symm a, congrArg Subtype.val (eA.apply_symm_apply a), rfl⟩
  refine ⟨φ, hφ, fun r b Γ b' P ⟨v, hv, hI⟩ hP => ?_⟩
  let val : Li' → Vz := fun e => if he : e ∈ M'.lat p' then ev ⟨e, he⟩ else 0
  have hval : ∀ e (he : e ∈ M'.lat p'), val e = ev ⟨e, he⟩ := fun e he => dif_pos he
  have h0 : val 0 = 0 := by
    rw [hval 0 (zero_mem _)]
    exact map_zero ev
  have hadd : ∀ e ∈ M'.lat p', ∀ e' ∈ M'.lat p', val (e + e') = val e + val e' := fun e he e' he' => by
    rw [hval _ (add_mem he he'), hval e he, hval e' he']
    exact map_add ev ⟨e, he⟩ ⟨e', he'⟩
  have hsmul : ∀ a : regAt ξ' p', ∀ e ∈ M'.lat p', val ((a : Ω') • e) = φ a • val e := fun a e he => by
    have hm : (a : Ω') • e ∈ M'.lat p' := (M'.lat p').smul_mem a he
    rw [hval _ hm, hval e he]
    exact hev2 a (φ a) ⟨e, he⟩ (hφ a)
  have hpick : ∀ e (w : epsAt z ⟶ t'.G), M'.ValAt z e w → e ∈ M'.lat p' ∧ w = MR.pt (val e) := by
    intro e w hw
    obtain ⟨x, hx⟩ := MR.onto w (GrNorm.tan_of_valAt hw)
    rw [← hx] at hw ⊢
    obtain ⟨he, e2⟩ := (hev1 _ _).1 hw
    exact ⟨he, by rw [hval e he, e2]⟩
  have hu := fun k => val_unique hξ M (z := z ≫ f) hp (hv k)
  have hdown := fun k => HodgePull.value_pull (M' := M') (j := j) hd m.cart hpt hq hp (hu k).1
  choose w w' hw hw' hww using hdown
  have hwv : ∀ k, w k = v k := fun k => (hu k).2 _ (hw k)
  have hjL : ∀ k, j (b k) ∈ M'.lat p' := fun k => (hpick _ _ (hw' k)).1
  have hw'e : ∀ k, w' k = MR.pt (val (j (b k))) := fun k => (hpick _ _ (hw' k)).2
  have hb'L : ∀ k, b' k ∈ M'.lat p' := fun k => by
    rw [hP k]
    exact Submodule.sum_mem _ fun l _ => (M'.lat p').smul_mem (P l k) (hjL l)
  have hbv : ∀ k, val (b' k) = ∑ l, (P.map φ) l k • val (j (b l)) := fun k => by
    rw [hP k]
    exact GrNorm.val_sum h0 hadd hsmul hjL (fun l => P l k) Finset.univ
  refine ⟨fun k => MR.pt (val (b' k)), fun k => (hev1 _ _).2 ⟨hb'L k, (hval _ _).symm⟩, fun p q => ?_⟩
  simp only [hbv]
  refine HodgePull.gram_comb MR (fun l => val (j (b l))) Γ p (fun a c => ?_) (HodgePull.hodgeInnerProduct_unique m) _ p q
  rw [← hw'e, ← hw'e]
  refine ((GlobalTheory.T.hodge_inner_product_pullback_unique E H X' X t' t f m z (w' a) (w' c) (w a) (w c) (hww a) (hww c)).1 _).2 ?_
  rw [hwv, hwv]
  exact hI a c
