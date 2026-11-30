-- Prove2me | Definitions.hex_f5.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StImageDimLe
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StImageDimLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T01:33:54.719674+00:00
-- url     : https://prove2.me/theorems/f5ae4d85-e537-4efc-ab2c-3b7d2e70e5c9
-- title:
--   St Image Dim Le
-- statement:
--   Definitions and structural lemmas for St Image Dim Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StImageDimLe.lean

import Mathlib
import Definitions.hex_6e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
def ImageDimLe.Statement : Prop :=
  ∀ (n m : ℕ) (P : Ideal (MvPolynomial (Fin n) ℂ)) (Q : Fin m → MvPolynomial (Fin n) ℂ), P.IsPrime →
    ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ RingHom.ker ((Ideal.Quotient.mkₐ ℂ P).comp (aeval Q))) ≤
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ P)
end
end GroundTheory.Heights₂.Heights


