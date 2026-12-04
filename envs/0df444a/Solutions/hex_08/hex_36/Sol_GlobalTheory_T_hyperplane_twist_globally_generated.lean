-- Prove2me | solution 1 for GlobalTheory.T.hyperplane_twist_globally_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:07:54.9276+00:00
-- url     : https://prove2.me/submissions/977d47ca-d9e8-4321-addb-4fb7b445c168

import Mathlib
import Definitions.hex_bc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGenerated
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_1c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGeneratedStatement
import Theorems.hex_74.hex_0d.Thm_GlobalTheory_CompanionTheory_SerreBpf_eventually_basePointFree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Var ℂ) (i : Fin (Y.N + 1)) (hi : Y.ι (genericPoint Y.X) ∈ ProjSpace.chart ℂ Y.N i) (Δ : Y.Dv), ∀ᶠ m : ℕ in Filter.atTop, ∃ (L : LB Y.X) (r : L.ι → Y.Fnˣ) (n : ℕ) (b : Fin n → L.Sec), L.IsLB ∧ Presents (Δ + m • Y.hyp hi) L r ∧ ⨆ j, nonzeroLocus (b j) = ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.SerreBpf.eventually_basePointFree | exact GlobalTheory.CompanionTheory.SerreBpf.eventually_basePointFree | (intros; apply GlobalTheory.CompanionTheory.SerreBpf.eventually_basePointFree <;> assumption)
end _root_.GlobalTheory.T
