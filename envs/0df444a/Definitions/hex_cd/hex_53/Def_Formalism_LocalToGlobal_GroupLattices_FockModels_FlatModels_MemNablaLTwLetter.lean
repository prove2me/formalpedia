-- Prove2me | Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:42:27.984235+00:00
-- url     : https://prove2.me/theorems/cd5334d3-4a40-449a-9e62-eb638d0391d0
-- title:
--   Mem Nabla LTw Letter
-- statement:
--   Definitions and structural lemmas for Mem Nabla LTw Letter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
def Aa {K : Type} [Field K] {m : ℕ} (vec : Bool) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  if vec then g else (g⁻¹).transpose
section Multi
variable {S : Type} [Fintype S] [DecidableEq S]
end Multi
end Formalism.L2.G.Model


