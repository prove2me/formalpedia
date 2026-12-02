-- Prove2me | Definitions.hex_c5.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHolds
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:44.749127+00:00
-- url     : https://prove2.me/theorems/c52d3eb3-2175-5f81-8890-4f075c2b3d01
-- title:
--   Prop FTop Holds
-- statement:
--   Definitions and structural lemmas for Prop FTop Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PropFTopHolds.lean

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_a4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaTermLogDegreeBoundStatement
import Definitions.hex_92.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HBBound
import Definitions.hex_83.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootFlatPushforwardGeoFunStatement
import Definitions.hex_ee.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SumLogPrimeDivPredBoundStatement
import Theorems.hex_7f.hex_50.Thm_GlobalTheory_T_delta_term_log_degree_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
def propFTopE {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (T : RootTower Ψ N)
    (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (p : ℕ) (τ : Ψ) : ℝ :=
  if hp : 2 ≤ p then Classical.choose (GlobalTheory.T.delta_term_log_degree_bound Ψ N T.j p τ (frob p τ) T.j_lt.le hp) else 0
end GlobalTheory.CompanionTheory.Ar.Flat


