-- Prove2me | solution 1 for GlobalTheory.T.snc_resolution_compact_embedded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:58.250066+00:00
-- url     : https://prove2.me/submissions/3fc817db-9cde-4f9f-94d1-90d8d6cc870a

import Mathlib
import Definitions.hex_0c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbedded
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_24.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncResolutionCompactEmbeddedStatement
import Theorems.hex_e5.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_SncRes_Top_compact_open_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Cmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MvPolynomial (Σ k, ι k) ℂ)), ReciprocityTheory.AnForm.R.IsMultiHomogIdeal P → CompactSpace (SncRes.Pts P) ∧ ∀ p : (k : K) → ι k, IsOpen (SncRes.src P p) ∧ Topology.IsEmbedding (fun x : SncRes.src P p => SncRes.coord P p x) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top.compact_open_embedding | exact GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top.compact_open_embedding | (intros; apply GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.Top.compact_open_embedding <;> assumption)
end _root_.GlobalTheory.T
