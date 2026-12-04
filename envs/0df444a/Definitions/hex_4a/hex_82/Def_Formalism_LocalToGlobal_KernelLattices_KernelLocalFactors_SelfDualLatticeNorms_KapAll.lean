-- Prove2me | Definitions.hex_4a.hex_82.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapAll
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:13:58.339181+00:00
-- url     : https://prove2.me/theorems/4a82e951-6d4d-5056-9c21-9d13e8384ccb
-- title:
--   Kap All
-- statement:
--   Definitions and structural lemmas for Kap All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/KapAll.lean

import Definitions.hex_27.hex_d1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LiftOneFormsToCompatibleApply
import Definitions.hex_c8.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapNon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.KS
open Formalism.MainNotions
open Formalism.L2.Th1.H (IsSelfDual)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
end Formalism.L2.Ker.KS


