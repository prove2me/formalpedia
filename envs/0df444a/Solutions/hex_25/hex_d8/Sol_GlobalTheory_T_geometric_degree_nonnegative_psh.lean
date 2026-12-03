-- Prove2me | solution 1 for GlobalTheory.T.geometric_degree_nonnegative_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:45:48.485551+00:00
-- url     : https://prove2.me/submissions/653d7cde-bd32-4c3d-afa3-7926662a3cb7

import Mathlib
import Definitions.hex_7e.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePsh
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_b7.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GeometricDegreeNonnegativePshStatement
import Theorems.hex_2c.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_nonneg_degree_horizontal_curve


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (D : ℕ) (σ : Type) [Fintype σ] (S : AnSys D σ) (P : Ideal (MRing ι)) (Re : Realis S P) (Fl : Set σ), (∀ a ∈ Fl, ∀ t, IsPsh S.A ((S.potT a t).rsmul (-1)) ∧ IsPsh S.A (S.potT a t)) → Re.J = ⊤ → ∀ n : σ → ℤ, (∀ a ∉ Fl, 0 ≤ n a) → ∀ W : Ideal (MRing ι), IsArithVar W 2 → P ≤ W → 0 ≤ geomDeg W (combLine Re.ref n) 1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.nonneg_degree_horizontal_curve | exact GlobalTheory.CompanionTheory.Ar.PB.nonneg_degree_horizontal_curve | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.nonneg_degree_horizontal_curve <;> assumption)
end _root_.GlobalTheory.T
