-- Prove2me | Definitions.hex_1b.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_AdmissibleFunctionClassClosureProperties
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_AdmissibleFunctionClassClosureProperties
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:01:19.291868+00:00
-- url     : https://prove2.me/theorems/1be7dd60-87e4-5a7d-9acb-005a110116d3
-- title:
--   Admissible Function Class Closure Properties
-- statement:
--   Definitions and structural lemmas for Admissible Function Class Closure Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/AdmissibleFunctionClassClosureProperties.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open scoped ContDiff
section aux
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
def pA (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Subalgebra ℂ (V → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun l : V →ₗ[ℝ] ℂ => (l : V → ℂ))
end aux


