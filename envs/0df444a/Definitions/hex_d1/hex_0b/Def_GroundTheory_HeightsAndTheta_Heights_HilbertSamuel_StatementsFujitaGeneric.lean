-- Prove2me | Definitions.hex_d1.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaGeneric
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:46.833836+00:00
-- url     : https://prove2.me/theorems/d10b597e-7dc0-50ca-a0bb-d4d01bf8867e
-- title:
--   Statements Fujita Generic
-- statement:
--   Definitions and structural lemmas for Statements Fujita Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFujitaGeneric.lean

import Mathlib
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_61.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedModOfSubsingleton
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def FujitaGeneric.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
    (P : Ideal (MRing ι)) (D : ℕ) (a : K → ℤ),
    IsArithVar P (D + 1) → NefOnGenericDeg P a →
    ∃ m : ℕ, ∀ n i : ℕ, 1 ≤ i →
      Subsingleton (KH.cechHc ι (KH.quotPart ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ))))
        ((n : ℤ) • a + fun _ => (m : ℤ)) i)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


