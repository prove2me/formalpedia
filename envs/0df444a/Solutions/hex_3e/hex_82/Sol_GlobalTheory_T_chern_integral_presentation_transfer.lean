-- Prove2me | solution 1 for GlobalTheory.T.chern_integral_presentation_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:38:56.518048+00:00
-- url     : https://prove2.me/submissions/c09c5dfd-668b-4f4a-9f7f-2cda0b5b0902

import Mathlib
import Definitions.hex_9c.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationTransfer
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_2a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationTransferStatement
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_CompanionTheory_ChernTransport_transport
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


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
theorem _root_.solution : ∀ (Y : Var ℂ) (Δ : Y.Dv) (L L' : LB Y.X) (r : L.ι → Y.Fnˣ) (r' : L'.ι → Y.Fnˣ), Presents Δ L r → Presents Δ L' r' → ∀ φ : Weight Y.str (RingHom.id ℂ) L, φ.IsCInf → ∃ ψ : Weight Y.str (RingHom.id ℂ) L', ψ.IsCInf ∧ ψ.chernInt Y.dim Set.univ (fun _ => 1) = φ.chernInt Y.dim Set.univ (fun _ => 1) := by
  first | exact @GlobalTheory.CompanionTheory.ChernTransport.transport | exact GlobalTheory.CompanionTheory.ChernTransport.transport | (intros; apply GlobalTheory.CompanionTheory.ChernTransport.transport <;> assumption)
end _root_.GlobalTheory.T
