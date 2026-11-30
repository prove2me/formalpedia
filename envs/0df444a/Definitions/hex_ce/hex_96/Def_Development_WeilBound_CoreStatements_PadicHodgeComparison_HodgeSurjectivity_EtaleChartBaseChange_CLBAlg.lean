-- Prove2me | Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:56.977118+00:00
-- url     : https://prove2.me/theorems/ce96de5e-0375-4f0a-922e-727c2a05a1e8
-- title:
--   CLBAlg
-- statement:
--   Definitions and structural lemmas for CLBAlg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBAlg.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace CrystallineSemistableComparison.Onto.CLB
def chartMapKXT {K : Type} [CommRing K] {n d : ℕ} (k : Fin d) :
    MvPolynomial (Fin n ⊕ Fin d) K →+* MvPolynomial (Fin n ⊕ Fin d) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
    (fun j => if j = k then MvPolynomial.X (Sum.inr k) else MvPolynomial.X (Sum.inr k) * MvPolynomial.X (Sum.inr j)))
end CrystallineSemistableComparison.Onto.CLB
end


