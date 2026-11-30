-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitLattice.sigmaGL_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:32:02.369239+00:00
-- url     : https://prove2.me/submissions/6206cbb9-cbd1-48c7-9179-5edb3754dad3

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_4d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFourthProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitLattice
open PositivityTheory.Rg.Tf.Loc
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnitLattice
theorem _root_.solution {k E : Type*} [Field k] [Field E] [Algebra k E] (σ : E ≃ₐ[k] E)
    (y : GL (Fin n) k) : sigmaGL σ (incl y) = incl y := by
  apply Units.ext
  ext i j
  exact σ.commutes _
end GlobalTheory.CompanionTheory.UnitLattice
