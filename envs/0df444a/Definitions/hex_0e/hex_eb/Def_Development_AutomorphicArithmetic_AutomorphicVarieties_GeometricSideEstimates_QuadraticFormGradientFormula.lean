-- Prove2me | Definitions.hex_0e.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_QuadraticFormGradientFormula
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_QuadraticFormGradientFormula
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:05:36.308788+00:00
-- url     : https://prove2.me/theorems/0eebd514-222e-5ba6-9537-7cbeba17c8ad
-- title:
--   Quadratic Form Gradient Formula
-- statement:
--   Definitions and structural lemmas for Quadratic Form Gradient Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/QuadraticFormGradientFormula.lean

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_1b.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_AdmissibleFunctionClassClosureProperties
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_GeometricSideQuadraticFormIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped ContDiff
section
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end


