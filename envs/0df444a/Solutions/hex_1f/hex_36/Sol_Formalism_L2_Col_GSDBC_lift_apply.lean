-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.lift_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:17:03.036822+00:00
-- url     : https://prove2.me/submissions/2ffd1532-e4e3-4e74-b27d-da74160a8de2

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] (ι : K →+* L)
open Formalism.L2.Col.GSDBC
variable {ι} {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
namespace Formalism.L2.Col.GSDBC
theorem _root_.solution (φ : S.EqFun) (d' : S'.D) :
    ((b.lift φ : S'.EqFun) : S'.D → S'.V) d' = b.j ((φ : S.D → S.V) (b.eD d')) :=
  rfl
end Formalism.L2.Col.GSDBC
