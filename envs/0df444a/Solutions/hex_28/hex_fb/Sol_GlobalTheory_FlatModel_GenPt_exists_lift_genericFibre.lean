-- Prove2me | solution 1 for GlobalTheory.FlatModel.GenPt.exists_lift_genericFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:33:52.289338+00:00
-- url     : https://prove2.me/submissions/565fab24-02db-4275-a455-8cecf2a906b3

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_07.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonempty
import Definitions.hex_dc.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePointField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_FlatModel_bot_map
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_LocM_BaseMdl_isOpenImmersion_j
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_80.hex_a5.Thm_GlobalTheory_SS_Ord_isOpenImmersion_j
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
noncomputable section
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.GenPt
namespace GlobalTheory.FlatModel.GenPt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l' : Level H) (Xo' : Moduli Dw l') (c' : Coeff l') (W : ValuationSubring ℂ) (Y : Model Xo' c' (c'.V W).subtype) (p : ℕ), p.Prime → (p : ℂ) ∈ W.nonunits → (p : c'.F) ∈ (c'.V W).nonunits → ∀ (A : Type) [CommRing A] [IsDomain A] (ξ : Sp A ⟶ Y.X), ξ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Set.range Y.j → ∀ (K : Type) [Field K] (ψ : A →+* K), Function.Injective ψ → ∃ yy : Sp K ⟶ Xo'.XF c', yy ≫ Y.j = spMap ψ ≫ ξ := by
  intro E _ _ _ H Dw l' Xo' c' W Y p hp hW _ A _ _ ξ hξ K _ ψ hψ
  haveI : IsOpenImmersion Y.j := GlobalTheory.LocM.BaseMdl.isOpenImmersion_j hp hW Y
  have hr : Set.range (spMap ψ ≫ ξ) ⊆ Set.range Y.j := by
    rintro _ ⟨x, rfl⟩
    have hx : x = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) := Subsingleton.elim _ _
    subst hx
    rw [bot_map hψ]
    exact hξ
  exact ⟨IsOpenImmersion.lift Y.j (spMap ψ ≫ ξ) hr, IsOpenImmersion.lift_fac _ _ _⟩
end GlobalTheory.FlatModel.GenPt
