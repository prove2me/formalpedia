-- Prove2me | Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
-- name    : GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:13:04.161924+00:00
-- url     : https://prove2.me/theorems/fb878ac5-d67b-52fd-aa00-e19333326a58
-- title:
--   PTot Formula
-- statement:
--   Definitions and structural lemmas for PTot Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
def totalDeriv (d : IndexData) (τ : Fin d.f) : Derivation ℚ (XPoly d) (XPoly d) :=
  ∑ i : Fin d.N, pderiv (τ, i)
end GroundTheory.Heights₂.Heights.TheoremB


