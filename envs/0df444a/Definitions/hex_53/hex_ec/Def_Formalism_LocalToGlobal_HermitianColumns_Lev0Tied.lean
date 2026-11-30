-- Prove2me | Definitions.hex_53.hex_ec.Def_Formalism_LocalToGlobal_HermitianColumns_Lev0Tied
-- name    : Formalism_LocalToGlobal_HermitianColumns_Lev0Tied
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:26:59.743666+00:00
-- url     : https://prove2.me/theorems/53ec1dae-4962-5baf-a76f-2b25cf6f66a1
-- title:
--   Lev0 Tied
-- statement:
--   Definitions and structural lemmas for Lev0 Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/Lev0Tied.lean

import Definitions.hex_d3.hex_49.Def_Formalism_LocalToGlobal_HermitianColumns_SplitGAlg
import Definitions.hex_66.hex_a8.Def_Formalism_LocalToGlobal_HermitianColumns_CocycleZeroMemInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def Lev0Tied (D : D7) (H : HermCols D) (aT : ∀ u, AtT D u (H.vT u) (H.Fv u)) : Type :=
  ∀ u, ColLevelX (H.lev0 u) (fun x => x ∈ D.host.K) (aT u).piU (H.vT u)
    (fun v c z => (D.fm u).fv 0 v c ((aT u).pr 0 v c z))
end Formalism.L2.Herm
end


