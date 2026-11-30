-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.tw_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:41:14.102203+00:00
-- url     : https://prove2.me/submissions/62ed074c-15ae-4be0-ab3d-8d7be9e541d9

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_b5.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairGeo
import Definitions.hex_3f.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpair
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_3b.hex_ad.Thm_PositivityTheory_HtPt_Twpair_bichar_mem_prodSpan
import Theorems.hex_f8.hex_74.Thm_PositivityTheory_HtPt_Twpair_exists_bichar
import Theorems.hex_4f.hex_40.Thm_PositivityTheory_HtPt_Twpair_finite_levGrp
import Theorems.hex_73.hex_c6.Thm_PositivityTheory_HtPt_Twpair_henselian
import Theorems.hex_85.hex_50.Thm_PositivityTheory_HtPt_Twpair_lev_surjective
import Theorems.hex_a9.hex_f8.Thm_PositivityTheory_HtPt_Twpair_prime_eq_bot_or_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) (y : Spec (CommRingCat.of O) ⟶ S) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (X : TorsTower p G y La) (B : La →ₗ[ℤ] La →ₗ[ℤ] ℤ) (ζ : ℕ → Oˣ), (∀ n, ζ n ^ p ^ n = 1) → X.PairingRegular B ζ → ∀ n, ∃ s ∈ prodSpan ((X.Γ n).btOrder ⊤), ∀ a b, s (lev p n a, lev p n b) = ((ζ n ^ B a b : Oˣ) : O) := by
  intro p hpp C _ _ _ v O _ _ _ hv _ _ S _ G _ _ _ y La _ _ _ X B ζ hζ hreg n
  have : ValuationRing O := ValuationRing.of_integers v hv
  have := finite_levGrp (La := La) hpp.out.ne_zero n
  obtain ⟨β, hβ⟩ := exists_bichar p n B (ζ n) (hζ n)
  obtain ⟨s, hs⟩ := hreg n
  refine ⟨_, bichar_mem_prodSpan (henselian hv) (fun P => ?_) (X.Γ n) β s fun a b => ?_, fun a b => ?_⟩
  · exact (prime_eq_bot_or_maximal hv P.asIdeal).imp id fun h => PrimeSpectrum.ext h
  · obtain ⟨a, rfl⟩ := lev_surjective p n a
    obtain ⟨b, rfl⟩ := lev_surjective p n b
    rw [hβ]
    exact hs a b
  · exact congrArg Units.val (hβ a b)
end PositivityTheory.HtPt.Twpair
