-- Prove2me | solution 1 for GlobalTheory.ChiGrid.WeilOver.exists_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:20:07.779038+00:00
-- url     : https://prove2.me/submissions/105bbf7e-345e-4a07-965e-7b47ef4fb353

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_d1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDualStatement
import Definitions.hex_cf.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGridStatement
import Definitions.hex_32.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilOver
import Theorems.hex_1a.hex_a2.Thm_GlobalTheory_ChiGrid_WeilOver_sigOK_negSp
import Theorems.hex_26.hex_88.Thm_GlobalTheory_ChiGrid_WeilOver_exists_vac_cos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ChiGrid_isCartanInv_neg
import Theorems.hex_91.hex_d3.Thm_GlobalTheory_ChiGrid_isSelfDualC_neg
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGrid GlobalTheory.ChiGrid.WeilOver
open GlobalTheory.LatVac GlobalTheory.PlaceDatum GlobalTheory.PlaceModel Formalism.IndefR.Mult
variable {D : D7}
namespace GlobalTheory.ChiGrid.WeilOver
theorem _root_.solution {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
    (hV : ∀ i, i ≤ D.R.m → (G.V (.grid i 0)).SigOK ∧ IsSelfDualC (G.V (.grid i 0)) (G.Λ (.grid i 0)))
    {e : AE D} (he : IsIdemSum e G.pl.W0) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D}
    (hθ : IsInfFam θ) (s B : ∀ X : Node, D.what₂.Tau → Matrix (Fin (G.V X).rank) (Fin (G.V X).rank) ℂ)
    (hs : ∀ X : Node, X.InRange D.R.m → IsMaj (G.V X) (s X) (B X))
    (om : ∀ p : Pair T, GA D (G.pS p) × GA D (G.pT p) →* Module.End ℂ (WO (G.pS p) (G.pT p) → ℂ))
    (hom : ∀ p : Pair T, p.InRange D.R.m → IsWeilDatumO ψ (G.pS p) (G.pT p) (G.chrS p) (G.chrT p) (om p)) :
    ∃ W : G.Weil, W.ψ = ψ ∧ W.θ = θ ∧ W.cart = s ∧ W.onb = B ∧ W.om = om := by
  have h1 : ∀ i, ∃ (f : WO (G.pS (.chi i 0)) (G.pT (.chi i 0)) → ℂ)
      (c : G.CosAt i → WO (G.pS (.chi i 0)) (G.pT (.chi i 0)) → ℂ), i < D.R.m →
      IsVacO ψ θ _ _ (G.cartS s (.chi i 0)) (G.onT s (.chi i 0)) (G.latS (.chi i 0) : Set _) (G.latT (.chi i 0) : Set _) f ∧
      ∀ κ : G.CosAt i, IsThetaAt ψ (symplO _ _) (heisO ψ _ _) e
        (latO (G.pS (.chi i 0)) (G.pT (.chi i 0)) (G.latS (.chi i 0) : Set _) (G.latT (.chi i 0) : Set _) fun _ => True) 1
        f (cosInd e κ) (c κ) := fun i => by
    by_cases hi : i < D.R.m
    swap
    · exact ⟨0, 0, fun h => absurd h hi⟩
    obtain ⟨f, c, h⟩ := exists_vac_cos hψ hθ (S := G.pS (.chi i 0)) (T := G.pT (.chi i 0))
      (sS := G.cartS s (.chi i 0)) (sT := G.onT s (.chi i 0)) (sigOK_negSp (hV (i + 1) hi).1) (hV i hi.le).1
      (fun τ => isCartanInv_neg (hs (.grid (i + 1) 0) ⟨hi, Nat.zero_le _⟩ τ).1)
      (fun τ => (hs (.grid i 0) ⟨hi.le, Nat.zero_le _⟩ τ).1) (ΛS := G.latS (.chi i 0)) (ΛT := G.latT (.chi i 0))
      (isSelfDualC_neg (hV (i + 1) hi).2) (hV i hi.le).2 he (G.pl.modul_ne_bot sc)
    exact ⟨f, c, fun _ => h⟩
  choose f c h using h1
  exact ⟨⟨ψ, hψ, θ, hθ, s, fun X hX τ => (hs X hX τ).1, B, fun X hX τ => (hs X hX τ).2, om, hom, f,
    fun i hi => (h i hi).1, c, e, he, fun i hi => (h i hi).2⟩, rfl, rfl, rfl, rfl, rfl⟩
end GlobalTheory.ChiGrid.WeilOver
