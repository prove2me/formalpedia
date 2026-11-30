-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.bichar_mem_prodSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:33:03.566294+00:00
-- url     : https://prove2.me/submissions/8fb2b361-0c07-401c-9c41-0f93102ac199

import Mathlib
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Definitions.hex_a4.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFinite
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_b5.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairGeo
import Theorems.hex_d8.hex_1b.Thm_PositivityTheory_HtPt_Twpair_isFinOpenSub
import Theorems.hex_b4.hex_65.Thm_PositivityTheory_HtPt_Twpair_regularAt_generic
import Theorems.hex_4b.hex_2b.Thm_PositivityTheory_HtPt_Twpair_exists_order
import Theorems.hex_e3.hex_e9.Thm_PositivityTheory_HtPt_Twpair_pair_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution [ValuationRing R] (hH : HenselianLocalRing R)
    (hdim : ∀ P : PrimeSpectrum R, P.asIdeal = ⊥ ∨ P = IsLocalRing.closedPoint R) [Finite T] (Γ : QFGroup R T)
    (β : T →* T →* Rˣ) (s : Γ((Γ.G ⊗ Γ.G).left, ⊤))
    (hs : ∀ a b, valAt (lift (Γ.pt a) (Γ.pt b)).left ⊤ le_top s = algebraMap R _ ((β a b : Rˣ) : R)) :
    (fun z : T × T => ((β z.1 z.2 : Rˣ) : R)) ∈ prodSpan (Γ.btOrder ⊤) := by
  have := Γ.quasiFinite
  have := Γ.separated
  have := Γ.quasiCompact
  have := Γ.finPres
  let U := GlobalTheory.finitePart Γ.G.hom
  have hU : ∀ x : Γ.G.left, Γ.G.hom x = IsLocalRing.closedPoint R → x ∈ U :=
    GlobalTheory.mem_finitePart_of_eq_closedPoint (R := CommRingCat.of R) Γ.G.hom
  have hF := isFinOpenSub Γ U (GlobalTheory.isFinite_finitePart (R := CommRingCat.of R) Γ.G.hom) hU
  obtain ⟨A, hA, hsec, hprod⟩ := exists_order Γ U hF
  have h1 := pair_ind R T (subH Γ hF) A β hA (hprod s _ fun z => hs z.1 z.2)
  have hle : indOrder (subH Γ hF).subtype A ≤ Γ.btOrder ⊤ := by
    intro f hf
    refine Algebra.subset_adjoin fun t g _ => ?_
    rcases hdim (Γ.G.hom g) with hg | hg
    · exact regularAt_generic Γ _ g hg
    · obtain ⟨σ, hσ⟩ := hsec _ (hf t)
      exact ⟨U, hU g hg, σ, fun h hh => hσ ⟨h, hh⟩ hh⟩
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hle ha, b, hle hb, rfl⟩
end PositivityTheory.HtPt.Twpair
