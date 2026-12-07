-- Prove2me | solution 2 for GroundTheory.Global.Elliptic.ELL.j_toEll
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:49.954171+00:00
-- url     : https://prove2.me/submissions/ead66d24-b99c-4e2d-bc70-73b5de5be705

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]
theorem solution (E : CMCurve K) : ELL.j E.toEll = E.curve.j := by 
  rfl
