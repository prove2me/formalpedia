-- Prove2me | Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
-- name    : Formalism_LocalToGlobal_Columns_DetChrJoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T00:14:11.756159+00:00
-- url     : https://prove2.me/theorems/5d87c1fe-28e4-5e19-b670-1cc710b8aa97
-- title:
--   Det Chr Joint
-- statement:
--   Definitions and structural lemmas for Det Chr Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrJoint.lean

import Mathlib
import Definitions.hex_b5.hex_f6.Def_Formalism_LocalToGlobal_Columns_DetChrLeaves
import Definitions.hex_a3.hex_81.Def_Formalism_LocalToGlobal_Columns_HeckeExHost
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
namespace DetChrL
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
section Joint
open Classical
variable {X : Fields} {Pr : Primes X}
end Joint
section Core
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end Core
end DetChrL
end Formalism.L2.Col


