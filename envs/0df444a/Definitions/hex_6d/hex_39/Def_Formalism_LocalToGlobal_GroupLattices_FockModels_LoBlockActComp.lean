-- Prove2me | Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:19:01.820973+00:00
-- url     : https://prove2.me/theorems/6d3936c8-d9a2-4c74-b0ed-b3c676435314
-- title:
--   Lo Block Act Comp
-- statement:
--   Definitions and structural lemmas for Lo Block Act Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/LoBlockActComp.lean

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}
def lo_edge (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1) :=
  ⟨e.src.map (nt_phi (G.P.W v) A), e.tgt.map (nt_phi (G.P.W v) A)⟩
end Formalism.L2.G.Model


