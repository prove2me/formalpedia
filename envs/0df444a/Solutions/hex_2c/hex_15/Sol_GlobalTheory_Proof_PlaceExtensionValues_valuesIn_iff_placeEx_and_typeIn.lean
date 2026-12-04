-- Prove2me | solution 1 for GlobalTheory.Proof.PlaceExtensionValues.valuesIn_iff_placeEx_and_typeIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:15.886176+00:00
-- url     : https://prove2.me/submissions/5dc54b93-eafd-4cfc-b3b0-b401688bff06

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
import Theorems.hex_83.hex_69.Thm_GlobalTheory_Proof_PlaceExtensionValues_placeEx_of_valuesIn
import Theorems.hex_5e.hex_9b.Thm_GlobalTheory_Proof_PlaceExtensionValues_valuesIn_iff_placeEx_of_typeIn
import Theorems.hex_f9.hex_1b.Thm_GlobalTheory_Proof_PlaceExtensionValues_typeIn_of_valuesIn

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
namespace GlobalTheory.Proof.PlaceExtensionValues
theorem _root_.solution (hV : R.models_HV)
    (hT : Bridge.FamTie R.B R.pl (R.Sb : Set (Pl D.host.E)) R.Q (labLL D) (fun τ => Bridge.lamRdef (Ptw D) τ) (FWT.lamV D)
      gramR c0R c0L) (hσ : σ'.comp jL = D.what₂.embLL) (hc : CoefficientBaseChange R i jL σ' (c0L i) c')
    {Cl : Type} {h : Cl → GA D (Vc D i)} {J' : Subgroup (Bridge.Gf (Vc D i))} (hJ : J' ≤ levJ R i t)
    (hr : Bridge.IsReps (Bridge.ratF (Vc D i)) J' (fun k => fin _ (h k))) (hne : ∃ x, formFn R i t x ≠ 0) :
    ValuesIn R i t c' ↔ PlaceEx R i t h c' ∧ TypeIn R i t σ' J' :=
  ⟨fun H => ⟨placeEx_of_valuesIn R i t c' H h, fun k _ => typeIn_of_valuesIn hV hT hσ hc hne H k trivial⟩,
    fun H => (valuesIn_iff_placeEx_of_typeIn hV hT hc hJ hr H.2).2 H.1⟩
end GlobalTheory.Proof.PlaceExtensionValues
