-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WittLevel.Van.van_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:24:47.910314+00:00
-- url     : https://prove2.me/submissions/62d7cb7a-2d76-4834-a7be-dcf811aac727

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0e.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_VanishingOfLadder
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Definitions.hex_9f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishingStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_d2.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneVanishAboveDim
import Theorems.hex_41.hex_e9.Thm_GlobalTheory_CompanionTheory_WittLevel_Van_dividedPowerFiltration_eq_bot
import Theorems.hex_e8.hex_01.Thm_CrystallineSemistableComparison_Pb_vanishing_of_ladder
import Theorems.hex_c9.hex_d3.Thm_GlobalTheory_CompanionTheory_ChartFil_chart_grConst
import Theorems.hex_b8.hex_62.Thm_GlobalTheory_CompanionTheory_ChartMaps_good
import Theorems.hex_61.hex_c5.Thm_GlobalTheory_CompanionTheory_FlatChartP_exists_flat_chart
import Theorems.hex_de.hex_71.Thm_P2M_CrystallineSemistableComparison_Pb_Site_poly_all__af80d206028e
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittLevel GlobalTheory.CompanionTheory.WittLevel.Van
namespace GlobalTheory.CompanionTheory.WittLevel.Van
theorem _root_.solution {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (γ : DividedPowers I) (hI : I = ⊥) (p : ℕ) (hp : p ≠ 0)
    (hn : IsNilpotent (p : R)) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) (κ : O →+* R ⧸ I) {V : X.Opens} {e : ℕ}
    (c : Coord q V e) (d : ℕ) (he : e ≤ d) (j : ℕ) :
    Subsingleton (CH.H (sq (sFil (St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V}) ((d : ℤ) + 1)) (IdF.bot _)) j) := by
  obtain ⟨c', -, -⟩ := GlobalTheory.CompanionTheory.FlatChartP.exists_flat_chart γ p hp hn q κ c
  have hgood := GlobalTheory.CompanionTheory.ChartMaps.good c'
  have hQ : ∀ T, St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V} T → InU V T := by
    rintro T ⟨-, W, rfl, h⟩
    exact h
  have hD : St (γ := γ) (p := p) (q := q) (κ := κ) ⊤ {V} c'.D := ⟨trivial, V, rfl, c'.inV⟩
  obtain ⟨hpow, -⟩ := GlobalTheory.CompanionTheory.ChartFil.chart_grConst c' hgood _ hQ hD
  obtain ⟨PQ, hPQ⟩ := CrystallineSemistableComparison.Pb.Site.poly_all' γ p hp q κ ⊤ (Or.inl rfl) {V}
  refine CrystallineSemistableComparison.Pb.vanishing_of_ladder e PQ (a := sFil _) (b := fun _ => IdF.bot _) (c'.frame hgood _ hQ hD) ((d : ℤ) + 1)
    ⟨fun r' T x hx => ?_, fun r' _ => (hPQ r').1, fun r' _ => (hPQ r').2.1⟩ (fun r' h1 _ x hx => ?_) j
  · have h0 : x = 0 := hx
    rw [h0]
    exact Ideal.zero_mem _
  · have h2 : (show c'.D.B from x) ∈ c'.D.pdPow r'.toNat := hx
    rw [hpow, dividedPowerFiltration_eq_bot γ hI (by omega), Ideal.map_bot] at h2
    exact h2
end GlobalTheory.CompanionTheory.WittLevel.Van
