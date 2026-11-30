-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ggeo.lieModel_coordinates_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:29.60535+00:00
-- url     : https://prove2.me/submissions/2639a6b3-83a7-475e-b592-e1223efc1bf6

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_7e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelBaseChange
import Definitions.hex_6e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionBaseChange
import Theorems.hex_fc.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Ggeo_LieCoord_transport_pt
import Theorems.hex_4b.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Ggeo_LieCoord_rho_isActOf
import Theorems.hex_89.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_FlagFib_lieModel_liftBaseChange
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_41.Thm_GlobalTheory_T_lie_model_finite_projective
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ggeo
open LieCoord
namespace GlobalTheory.CompanionTheory.Ar.Ggeo
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S) (R : Type) [CommRing R] [IsLocalRing R] (x : Sp R ⟶ S), ∃ (n : ℕ) (M : LieModel t.G x (Fin n → R)) (ρ : 𝓞 E →+* Module.End R (Fin n → R)), M.IsActOf t.act.act ρ ∧ ∀ (R' : Type) [CommRing R'] (f : R →+* R') (x' : Sp R' ⟶ S), x' = spMap f ≫ x → ∃ (M' : LieModel t.G x' (Fin n → R')) (ρ' : 𝓞 E →+* Module.End R' (Fin n → R')), M'.IsActOf t.act.act ρ' ∧ (∀ u, (M'.pt (f ∘ u)).left = spMap (dualMap f) ≫ (M.pt u).left) ∧ ∀ a u, ρ' a (f ∘ u) = f ∘ ρ a u := by
  intro E _ _ _ H S t R _ _ x
  haveI := t.semi
  haveI : Smooth t.G.hom := ReciprocityTheory.ChartRestriction.G.Semi.IsSemiAbelian.smooth
  obtain ⟨V, _, _, ⟨M0⟩⟩ := GlobalTheory.CompanionTheory.Ar.lieModel_exists S t.G R x
  obtain ⟨hfin, hproj⟩ := GlobalTheory.T.lie_model_finite_projective S t.G R x V M0
  haveI : Module.Flat R V := inferInstance
  haveI : Module.Free R V := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R V
  let eV : V ≃ₗ[R] (Fin (Module.finrank R V) → R) := b.equivFun
  refine ⟨Module.finrank R V, transport M0 eV, rho t.act (transport M0 eV), rho_isActOf t.act _, ?_⟩
  intro R' _ f x' hx'
  subst hx'
  letI : Algebra R R' := f.toAlgebra
  obtain ⟨T, _, _, _, _, M', j, hlift, hbc⟩ :=
    GlobalTheory.CompanionTheory.Ar.FlagFib.lieModel_liftBaseChange S t.G R R' x V M0
  let eT : T ≃ₗ[R'] (Fin (Module.finrank R V) → R') := (hbc.basis b).equivFun
  have key : ∀ u : Fin (Module.finrank R V) → R, eT.symm (f ∘ u) = j (eV.symm u) := by
    intro u
    simp only [eT, eV, Module.Basis.equivFun_symm_apply, map_sum, map_smul, IsBaseChange.basis_apply,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact algebraMap_smul R' (u i) (j (b i))
  have hpt : ∀ u : Fin (Module.finrank R V) → R, ((transport M' eT).pt (f ∘ u)).left =
      spMap (dualMap f) ≫ ((transport M0 eV).pt u).left := by
    intro u
    rw [transport_pt, transport_pt, key]
    have h := hlift (eV.symm u)
    unfold LieModel.Lifts at h
    rw [Category.comp_id] at h
    exact h
  refine ⟨transport M' eT, rho t.act (transport M' eT), rho_isActOf t.act _, hpt, ?_⟩
  intro a u
  apply (transport M' eT).inj
  apply Over.OverMorphism.ext
  letI := t.act.hom a
  have h1 := rho_isActOf t.act (transport M' eT) a (f ∘ u)
  have h2 := rho_isActOf t.act (transport M0 eV) a u
  rw [h1, Over.comp_left, hpt, hpt, h2, Over.comp_left, Category.assoc]
end GlobalTheory.CompanionTheory.Ar.Ggeo
