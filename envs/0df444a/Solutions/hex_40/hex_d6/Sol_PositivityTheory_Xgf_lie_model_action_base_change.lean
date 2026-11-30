-- Prove2me | solution 1 for PositivityTheory.Xgf.lie_model_action_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:44:52.029662+00:00
-- url     : https://prove2.me/submissions/de1a444a-34e1-4321-98d2-63647679b753

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_7e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelBaseChange
import Definitions.hex_f3.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GModel
import Theorems.hex_8e.hex_d6.Thm_PositivityTheory_Xgf_TransportLieModel_rho_isActOf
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
open PositivityTheory PositivityTheory.Xgf
open TransportLieModel
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S) (R : Type) [CommRing R] [IsLocalRing R] (x : Sp R ⟶ S), ∃ (n : ℕ) (M : LieModel t.G x (Fin n → R)) (ρ : 𝓞 E →+* Module.End R (Fin n → R)), M.IsActOf t.act.act ρ ∧ ∀ (R' : Type) [CommRing R'] (f : R →+* R') (x' : Sp R' ⟶ S), x' = spMap f ≫ x → ∃ (M' : LieModel t.G x' (Fin n → R')) (ρ' : 𝓞 E →+* Module.End R' (Fin n → R')), M'.IsActOf t.act.act ρ' ∧ (∀ u, (M'.pt (f ∘ u)).left = spMap (dualMap f) ≫ (M.pt u).left) ∧ ∀ a u, ρ' a (f ∘ u) = f ∘ ρ a u := by
  intro E _ _ _ H S t R _ _ x
  letI := t.grp
  haveI := t.comm
  haveI : Smooth t.G.hom := t.semi.smooth
  obtain ⟨L, _, _, ⟨M0⟩⟩ := lieModel_exists S t.G R x
  obtain ⟨hfin, hproj⟩ := T.lie_model_finite_projective S t.G R x L M0
  haveI := hfin
  haveI := hproj
  haveI : Module.Free R L := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R L
  let M := transport M0 b.equivFun
  refine ⟨Module.finrank R L, M, rho t.act M, rho_isActOf t.act M, ?_⟩
  intro R' _ f x' hx'
  subst hx'
  letI : Algebra R R' := f.toAlgebra
  obtain ⟨T', _, _, _, _, M1, j, hj, hbc⟩ := FlagFib.lieModel_liftBaseChange S t.G R R' x L M0
  let b' := hbc.basis b
  let M' : LieModel t.G (spMap f ≫ x) (Fin (Module.finrank R L) → R') := transport M1 b'.equivFun
  have key : ∀ u : Fin (Module.finrank R L) → R, b'.equivFun.symm (f ∘ u) = j (b.equivFun.symm u) := by
    intro u
    apply b'.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    rw [Module.Basis.equivFun_apply, IsBaseChange.basis_repr_comp_apply, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  have hpt : ∀ u, M'.pt (f ∘ u) = M1.pt (j (b.equivFun.symm u)) := by
    intro u
    show M1.pt (b'.equivFun.symm (f ∘ u)) = _
    rw [key]
  refine ⟨M', rho t.act M', rho_isActOf t.act M', ?_, ?_⟩
  · intro u
    rw [hpt]
    have h3 := hj (b.equivFun.symm u)
    simp only [LieModel.Lifts, Category.comp_id] at h3
    exact h3
  · intro a u
    apply M'.inj
    have h1 := rho_isActOf t.act M' a (f ∘ u)
    have h2 : M0.pt (b.equivFun.symm (rho t.act M a u)) = M0.pt (b.equivFun.symm u) ≫ t.act.act a :=
      rho_isActOf t.act M a u
    rw [h1, hpt, hpt]
    have h3 := hj (b.equivFun.symm u)
    have h4 := hj (b.equivFun.symm (rho t.act M a u))
    simp only [LieModel.Lifts, Category.comp_id] at h3 h4
    ext1
    rw [Over.comp_left, h3, h4, h2, Over.comp_left, Category.assoc]
end PositivityTheory.Xgf
