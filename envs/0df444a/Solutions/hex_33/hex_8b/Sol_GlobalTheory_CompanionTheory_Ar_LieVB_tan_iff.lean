-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.tan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:10.936066+00:00
-- url     : https://prove2.me/submissions/2bf4f75e-fb1a-48c9-bc8f-3a7e89794e48

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_ac.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_exists
import Theorems.hex_9e.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_inj
import Theorems.hex_ae.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_unique
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_onto
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_base
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (φ : T →+* T') {x' : Spec (CommRingCat.of T') ⟶ X}
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ x = x') (hc : IsChart J J₀) (hd : IsCoord d w)
    (hε : IsUnitIn J x ε) (y : Fin g → T') (v₀ : LieEx.ob x' T' ⟶ G) (hv₀ : Co A J (φ.comp ε) w v₀ y) :
    (∃ v : epsAt x ⟶ G, IsTanAt G x v ∧ v₀.left = Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ v.left) ↔
      ∀ i, y i ∈ φ.range := by
  constructor
  · rintro ⟨v, hv, he⟩ i
    obtain ⟨t, ht⟩ := co_exists (w := w) hc hε v ((LieEx.isTanAt_iff _ G _).1 hv)
    rw [co_unique hv₀ (co_base φ he ht)]
    exact ⟨t i, rfl⟩
  · intro h
    choose t ht using h
    obtain ⟨v, hz, hv⟩ := co_onto hc hε hd t
    refine ⟨v, (LieEx.isTanAt_iff _ G _).2 hz, ?_⟩
    have hb := co_base (x' := x') (v' := (LieCarrier.epsHom φ x x' hφ ≫ v : epsAt x' ⟶ G)) φ rfl hv
    have e1 : y = fun i => φ (t i) := funext fun i => (ht i).symm
    have e2 : v₀ = LieCarrier.epsHom φ x x' hφ ≫ v := co_inj hd hv₀ (e1 ▸ hb)
    exact congrArg (fun k : epsAt x' ⟶ G => k.left) e2
end GlobalTheory.CompanionTheory.Ar.LieVB
