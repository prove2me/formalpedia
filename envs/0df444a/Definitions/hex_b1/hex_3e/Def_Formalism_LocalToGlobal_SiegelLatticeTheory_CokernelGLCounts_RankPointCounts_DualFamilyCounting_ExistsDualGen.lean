-- Prove2me | Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:31:30.847893+00:00
-- url     : https://prove2.me/theorems/b13efa1d-2829-5ce7-bf27-55e36c773f97
-- title:
--   Exists Dual Gen
-- statement:
--   Definitions and structural lemmas for Exists Dual Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/ExistsDualGen.lean

import Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
namespace Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable {r : ℕ}
def Wsp (e y : Fin r → S.V) (z : S.V) : Submodule E S.V :=
  LinearMap.ker (LinearMap.pi (Sum.elim (Sum.elim (fun a => S.hT (e a)) (fun a => S.hT (y a)))
    (fun _ : Unit => S.hT z)) : S.V →ₗ[E] ((Fin r ⊕ Fin r) ⊕ Unit → E))
end Gen
section D7
variable (D : Formalism.BasicNotions.D7)
end D7
end Formalism.L2.SG.Pf.Cnt.R1


