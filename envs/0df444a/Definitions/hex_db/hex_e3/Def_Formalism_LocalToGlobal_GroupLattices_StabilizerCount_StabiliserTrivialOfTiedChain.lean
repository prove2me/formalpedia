-- Prove2me | Definitions.hex_db.hex_e3.Def_Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
-- name    : Formalism_LocalToGlobal_GroupLattices_StabilizerCount_StabiliserTrivialOfTiedChain
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:19:44.320791+00:00
-- url     : https://prove2.me/theorems/dbe36a06-6279-5572-ad0f-03868e19c6f8
-- title:
--   Stabiliser Trivial Of Tied Chain
-- statement:
--   Definitions and structural lemmas for Stabiliser Trivial Of Tied Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/StabilizerCount/StabiliserTrivialOfTiedChain.lean

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.G.StabilizerCardinality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def Stab0Used (D : D7) : Prop :=
  (∀ u c, Nat.card ((D.mem u).C.stab 0 c) = 1) ∧
    ∀ u μ, DV.Used D μ → ∀ c, Nat.card ((D.chTw u μ).stab 0 c) = 1
def TwStab0Tie (D : D7) : Prop :=
  ∀ u μ, DV.Used D μ → μ ≠ D.what₂.mu0 → ∃ e : (D.mem u).C.cls 0 ≃ (D.chTw u μ).cls 0,
    ∀ c, Nonempty ((D.mem u).C.stab 0 c ≃* (D.chTw u μ).stab 0 (e c))
end Formalism.L2.G.StabilizerCardinality
end


