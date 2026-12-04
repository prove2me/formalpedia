-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.valuesIn_iff_forall_placeEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:10.686547+00:00
-- url     : https://prove2.me/submissions/51da73f0-4c20-4f83-a56e-5caab22701d0

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_af.hex_6f.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_iff
import Theorems.hex_83.hex_69.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_of_valuesIn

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
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution :
    ValuesIn R i t c' ↔ ∀ (Cl : Type) (h : Cl → GA D (Vc D i)), PlaceEx R i t h c' := by
  refine ⟨fun H Cl h => placeEx_of_valuesIn R i t c' H h, fun H x g => ?_⟩
  obtain ⟨h, hh⟩ := (finHom (Vc D i)).rangeRestrict_surjective g
  obtain ⟨v, hv⟩ := (placeEx_iff R i t c' fun _ : Unit => h).1 (H Unit _) x ()
  exact ⟨v, hv.trans (congrArg _ hh)⟩
end GlobalTheory.Proof.PlaceExtensionValues
