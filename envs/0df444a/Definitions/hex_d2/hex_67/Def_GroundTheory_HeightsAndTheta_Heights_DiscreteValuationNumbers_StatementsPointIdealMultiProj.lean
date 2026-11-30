-- Prove2me | Definitions.hex_d2.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPointIdealMultiProj
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPointIdealMultiProj
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:33:59.09364+00:00
-- url     : https://prove2.me/theorems/d267e538-055d-4bae-adf3-f78d24d7e8ec
-- title:
--   Statements Point Ideal Multi Proj
-- statement:
--   Definitions and structural lemmas for Statements Point Ideal Multi Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/StatementsPointIdealMultiProj.lean

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
def PointIdealMultiProj.Statement : Prop :=
  ∀ (F : Type) [Field F] (L : Type) [Field L] [Algebra F L]
    (K : Type) [DecidableEq K] (ι : K → Type) (z : (Σ k, ι k) → L),
    (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → IsMultiProjPrime (pointIdeal F z)
end
end GroundTheory.Heights₂.Heights.NumbersDVR


