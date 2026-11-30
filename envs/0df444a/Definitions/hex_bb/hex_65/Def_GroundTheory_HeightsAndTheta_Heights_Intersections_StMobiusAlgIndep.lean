-- Prove2me | Definitions.hex_bb.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StMobiusAlgIndep
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StMobiusAlgIndep
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:21:33.264848+00:00
-- url     : https://prove2.me/theorems/bb65931e-bba0-4820-828f-608fed846323
-- title:
--   St Mobius Alg Indep
-- statement:
--   Definitions and structural lemmas for St Mobius Alg Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StMobiusAlgIndep.lean

import Mathlib
import Definitions.hex_fb.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreProduct
import Definitions.hex_03.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
def MobiusAlgIndep.Statement : Prop :=
  ∀ (Ω : Type) [Field Ω] (Φ : Type) [Field Φ] [Algebra Ω Φ] (n : ℕ) (a : Fin n → Φ) (p q p' q' : Ω),
    AlgebraicIndependent Ω a → p * q' - q * p' ≠ 0 →
      (∀ j, algebraMap Ω Φ p' + a j * algebraMap Ω Φ q' ≠ 0) ∧
      AlgebraicIndependent Ω fun j =>
        (algebraMap Ω Φ p + a j * algebraMap Ω Φ q) / (algebraMap Ω Φ p' + a j * algebraMap Ω Φ q')
end
end GroundTheory.Heights₂.Heights.Inter


