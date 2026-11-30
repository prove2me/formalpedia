-- Prove2me | solution 1 for PositivityTheory.Xgn.FramedPointSpecialization.frame_up_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:57:19.997204+00:00
-- url     : https://prove2.me/submissions/0858a678-f263-41c0-b1b5-4f4f5fd82ce8

import Mathlib
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_36.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtension
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Theorems.hex_65.hex_9d.Thm_PositivityTheory_Xgn_FramedPointSpecialization_frame_iff
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_b2.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_EigBase_frame_base
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieProj_lie_finite_projective_baseChange
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_act
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_T_exists_lie_model_base_change
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FramedPointSpecialization
namespace PositivityTheory.Xgn.FramedPointSpecialization
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {F F' : Type} [Field F]
    [Field F'] (f : F →+* F') (x : Sp F ⟶ S) (x' : Sp F' ⟶ S) (hx : x' = spMap f ≫ x) {P : Type} [CommRing P]
    (act : OAct P G) (σ : P →+* F) (n : ℕ) :
    (∀ v : Fin n → (epsAt x ⟶ G), IsEigFrame act x σ v → ∃ v' : Fin n → (epsAt x' ⟶ G),
      IsEigFrame act x' (f.comp σ) v' ∧ ∀ i, (v' i).left = spMap (dualMap f) ≫ (v i).left) ∧
    ∀ v' : Fin n → (epsAt x' ⟶ G), IsEigFrame act x' (f.comp σ) v' →
      ∃ v : Fin n → (epsAt x ⟶ G), IsEigFrame act x σ v := by
  letI := f.toAlgebra
  subst hx
  obtain ⟨V, _, _, ⟨M⟩⟩ := lieModel_exists S G F x
  obtain ⟨T, _, _, _, _, M', j, hl, hj⟩ := GlobalTheory.T.exists_lie_model_base_change S G F F' x V M
  obtain ⟨ρ, hρ, -⟩ := lieModel_exists_unique_act S G F x V M P act.act act.hom act.one act.mul act.add
  obtain ⟨ρ', hρ', -⟩ := lieModel_exists_unique_act S G F' _ T M' P act.act act.hom act.one act.mul act.add
  have hl' : ∀ e, (M'.pt (j e)).left = spMap (dualMap (algebraMap F F')) ≫ (M.pt e).left := fun e => by
    have := hl e
    simpa [LieModel.Lifts] using this
  have hact : ∀ a e, ρ' a (j e) = j (ρ a e) := fun a e => M'.inj (Over.OverMorphism.ext (by
    rw [hρ' a (j e), Over.comp_left, hl', hl', hρ a e, Over.comp_left, Category.assoc]))
  refine ⟨fun v h => ?_, fun v' h => ?_⟩
  · choose u hu using fun i => M.onto (v i) (h.1 i).1
    obtain rfl : (fun k => M.pt (u k)) = v := funext hu
    obtain ⟨hli, hsp⟩ := (frame_iff M act ρ σ hρ u).1 h
    exact ⟨fun k => M'.pt (j (u k)), (frame_iff M' act ρ' _ hρ' _).2 (EigBase.frame_base hj σ hact hli hsp),
      fun i => hl' _⟩
  · choose u' hu' using fun i => M'.onto (v' i) (h.1 i).1
    obtain rfl : (fun k => M'.pt (u' k)) = v' := funext hu'
    obtain ⟨hli', hsp'⟩ := (frame_iff M' act ρ' _ hρ' u').1 h
    haveI : Module.Finite F V := (LieProj.lie_finite_projective_baseChange S G F x V M).1
    let b := Module.finBasis F (eigSp ρ σ)
    have hli : LinearIndependent F fun i => (b i : V) :=
      b.linearIndependent.map' (eigSp ρ σ).subtype (Submodule.ker_subtype _)
    have hsp : Submodule.span F (Set.range fun i => (b i : V)) = eigSp ρ σ := by
      have : (Set.range fun i => (b i : V)) = (eigSp ρ σ).subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨h1, h2⟩ := EigBase.frame_base hj σ hact hli hsp
    have e1 := finrank_span_eq_card h1
    have e2 := finrank_span_eq_card hli'
    have e3 : Submodule.span F' (Set.range fun i => j (b i : V)) = Submodule.span F' (Set.range u') :=
      h2.trans hsp'.symm
    rw [e3, e2, Fintype.card_fin, Fintype.card_fin] at e1
    subst e1
    exact ⟨fun i => M.pt (b i), (frame_iff M act ρ σ hρ _).2 ⟨hli, hsp⟩⟩
end PositivityTheory.Xgn.FramedPointSpecialization
