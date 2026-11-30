-- Prove2me | solution 1 for PositivityTheory.Xgn.isDerAtOne_comp_of_isDiffOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:46:41.287957+00:00
-- url     : https://prove2.me/submissions/a57b4366-3e75-4dd9-afb2-ed2a2f392bc4

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_eb.hex_4b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAtOneCompOfIsDiffOf
import Theorems.hex_50.hex_f4.Thm_PositivityTheory_Xgn_FunctionDerivativeEndomorphism_valAt_comp
import Theorems.hex_e8.hex_0c.Thm_PositivityTheory_Xgn_FunctionDerivativeEndomorphism_exists_endo
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] (Γ : QFGroup R T) (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (x : Spec (CommRingCat.of R) ⟶ S) (i : Γ.G.left ⟶ G.left) (N : ℕ), Γ.IsTorsionAlong G x N i → ∀ (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L) (a : G ⟶ G) [IsMonHom a] (B : L →ₗ[R] L), M.IsDiffOf a B → ∀ (α : T →* T), (∀ t, (Γ.pt (α t)).left ≫ i = (Γ.pt t).left ≫ i ≫ a.left) → ∀ (f : T → R) (w : Module.Dual R L), Γ.IsDerAtOne i M N f w → Γ.IsDerAtOne i M N (fun t => f (α t)) (w ∘ₗ B) := by
  intro R _ _ T _ Γ S G _ _ x i N h L _ _ M a _ B hB α hα f w hd
  obtain ⟨b, hb⟩ := PositivityTheory.Xgn.FunctionDerivativeEndomorphism.exists_endo Γ G x i N h a
  obtain ⟨s, hs, hv⟩ := hd
  refine ⟨(b.left.appLE ⊤ ⊤ le_top).hom s, ?_, ?_⟩
  · intro t
    rw [PositivityTheory.Xgn.FunctionDerivativeEndomorphism.valAt_comp]
    have ht : Γ.pt t ≫ b = Γ.pt (α t) := h.inj _ _ _ (by
      rw [Over.comp_left, Category.assoc, hb, hα])
    have e := congrArg Over.Hom.left ht
    rw [Over.comp_left] at e
    rw [e]
    exact hs (α t)
  · intro e
    obtain ⟨v, hv1, hv2, -⟩ := hv e
    obtain ⟨v', hv1', hv2', hv3'⟩ := hv (B e)
    refine ⟨v, hv1, hv2, ?_⟩
    rw [PositivityTheory.Xgn.FunctionDerivativeEndomorphism.valAt_comp]
    let Y : Over (Spec (CommRingCat.of R)) := Over.mk (v' ≫ Γ.G.hom)
    have hw : (v ≫ b.left) ≫ Γ.G.hom = Y.hom := by
      simp only [Y, Over.mk_hom, Category.assoc, Over.w]
      rw [hv1, hv1']
    have hvv := h.inj Y (Over.homMk (v ≫ b.left) hw) (Over.homMk v' rfl) (by
      simp only [Over.homMk_left, Category.assoc]
      rw [hb, ← Category.assoc, hv2, hv2', hB e, Over.comp_left, Category.assoc])
    have e2 := congrArg Over.Hom.left hvv
    simp only [Over.homMk_left] at e2
    rw [e2, hv3']
    simp only [LinearMap.comp_apply, map_one]
end PositivityTheory.Xgn
