-- Prove2me | solution 1 for GroundTheory.Global.bcDiff_invariantDifferential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:25:46.313675+00:00
-- url     : https://prove2.me/submissions/40aba212-25d5-4ba7-ae20-348cd4776fff

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Theorems.hex_06.hex_78.Thm_GroundTheory_Global_map_bcEmb_genericPoint
import Theorems.hex_5f.hex_e5.Thm_GroundTheory_Global_bcDiff_omegaAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable [DecidableEq F'] {E} {E' : WeierstrassCurve F}
variable (E)
namespace GroundTheory.Global
theorem _root_.solution :
    bcDiff (F' := F') E (invariantDifferential E) = invariantDifferential (E.baseChange F') := by
  rw [invariantDifferential, bcDiff_omegaAt, map_bcEmb_genericPoint]
  rfl
end GroundTheory.Global
