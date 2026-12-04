-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.rationalValuesAt_iff_placePinnedAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:48:55.478247+00:00
-- url     : https://prove2.me/submissions/773fe677-c80c-47a7-a3bf-09d91ec9928a

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_5e.hex_9b.Thm_GlobalTheory_Proof_PlaceExtensionValues_valuesIn_iff_placeEx_of_typeIn
import Theorems.hex_ef.hex_bc.Thm_GlobalTheory_Proof_PlaceExtensionValues_rationalValuesAt_iff_pins
import Theorems.hex_6d.hex_4c.Thm_GlobalTheory_Proof_PlaceExtensionValues_placePinnedAt_of_rationalValuesAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
variable {R i t c'}
variable {gramR : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) D.host.E}
  {c0R : VV D.what₂.LL (fun τ => Bridge.lamRdef (Ptw D) τ) →ₛₗ[D.what₂.embLL] R.cX.coef.W}
  {c0L : ∀ i : Fin D.R.m, VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).coef.W} {jL : D.what₂.LL →+* K'}
variable (R)
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution (hV : R.models_HV)
    (hex : ∀ i t, ∃ (Cl : Type) (_ : Fintype Cl) (h : Cl → GA D (Vc D i)) (bad : ℕ) (J' : Subgroup (Bridge.Gf (Vc D i)))
      (Lh : Cl → Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E)) (gam : Cl → ℕ) (vol : D.what₂.LL),
      RepsR R i t h bad J' Lh gam vol ∧ TypeIn R i t D.what₂.embLL J') :
    RationalValuesAt R ↔ PlacePinnedAt R := by
  refine ⟨placePinnedAt_of_rationalValuesAt R, fun H => (rationalValuesAt_iff_pins R).2 fun i K' _ jL σ' c' hp t => ?_⟩
  obtain ⟨Cl, _, h, bad, J', Lh, gam, vol, ⟨h1, h2, h3, h4, -, h6, h7⟩, hχ⟩ := hex i t
  have hP := H i K' jL σ' c' hp t Cl h bad J' Lh gam _ ⟨h1, h2, h3, h4, rfl, h6, h7⟩
  obtain ⟨hσ, gramR, c0R, c0L, hT, hc⟩ := hp
  refine (valuesIn_iff_placeEx_of_typeIn hV hT hc h3 h6 fun k hk => ?_).2 hP
  obtain ⟨a, ha⟩ := hχ k hk
  exact ⟨jL a, (RingHom.congr_fun hσ a).trans ha⟩
end GlobalTheory.Proof.PlaceExtensionValues
