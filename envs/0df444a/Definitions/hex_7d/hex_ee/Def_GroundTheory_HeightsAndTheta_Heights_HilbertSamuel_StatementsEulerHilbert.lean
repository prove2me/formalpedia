-- Prove2me | Definitions.hex_7d.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEulerHilbert
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEulerHilbert
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:53:54.607509+00:00
-- url     : https://prove2.me/theorems/7deeb51c-9438-552d-a57b-b6a069b77e78
-- title:
--   Statements Euler Hilbert
-- statement:
--   Definitions and structural lemmas for Statements Euler Hilbert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsEulerHilbert.lean

import Mathlib
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
def EulerHilbert.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Q : Ideal (MRingOver F ι)) (p : MvPolynomial K ℚ) (a₀ : ℕ),
    NumbersDVR.IsMultiProjPrime Q →
    (∀ a : K → ℕ, (∀ k, a₀ ≤ a k) →
      (hilbFn Q (fun k => (a k : ℤ)) : ℚ) = MvPolynomial.eval (fun k => (a k : ℚ)) p) →
    ∀ b : K → ℤ, (∀ i : ℕ, 1 ≤ i → Subsingleton (KH.cechHc ι (KH.quotPart F Q) b i)) →
      (Module.finrank F (KH.cechHc ι (KH.quotPart F Q) b 0) : ℚ) = MvPolynomial.eval (fun k => (b k : ℚ)) p
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


