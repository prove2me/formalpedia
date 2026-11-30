-- Prove2me | Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:46.545951+00:00
-- url     : https://prove2.me/theorems/955e3dbb-dd4e-40a0-9adf-6798c731bbab
-- title:
--   PLin Prime Base
-- statement:
--   Definitions and structural lemmas for PLin Prime Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]
def firstLin (n : T → ℤ) : MRing (stackedBlocks T) := ∑ t, n t • graphFirst t
def chartPt (a b : k) : Option (Fin 1) → k := fun o => o.elim a⁻¹ fun _ => b⁻¹
def chartEval (α : T → k) (M : T → Fin 1 → k) (a b : k) : MRing (stackedBlocks T) →+* k :=
  (eval (chartPt a b)).comp (linPointMap α M)
end LinearPrimeBase
end
end GroundTheory.Heights₂.Heights


