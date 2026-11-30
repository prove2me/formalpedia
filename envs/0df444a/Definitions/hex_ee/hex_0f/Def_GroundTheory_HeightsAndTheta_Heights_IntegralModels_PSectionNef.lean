-- Prove2me | Definitions.hex_ee.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSectionNef
-- name    : GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSectionNef
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:10:21.023988+00:00
-- url     : https://prove2.me/theorems/ee0f1d49-dec1-4e09-a505-c374cd3038cb
-- title:
--   PSection Nef
-- statement:
--   Definitions and structural lemmas for PSection Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSectionNef.lean

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PColonMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_3d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PGradedFinite
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Model
open MvPolynomial NumbersDVR
noncomputable section
section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {F : Type} [Field F]
end
end
end GroundTheory.Heights₂.Heights.Model


