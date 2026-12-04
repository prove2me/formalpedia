-- Prove2me | Definitions.hex_88.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_HRatInvOfTriv
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_HRatInvOfTriv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:46:34.146633+00:00
-- url     : https://prove2.me/theorems/883d445a-0f81-53a0-b68a-9f283d7df633
-- title:
--   HRat Inv Of Triv
-- statement:
--   Definitions and structural lemmas for HRat Inv Of Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/HRatInvOfTriv.lean

import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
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
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
def InvAt (i : G.comp) (L0 : G.P.Tup) (ξ : G.P.Xsp) : Prop :=
  ∀ γ : (G.lev i).Γ, (G.lev i).smul γ L0 = L0 → ((G.lev i).χ γ : G.O) • (G.lev i).actX γ ξ = ξ
def HRatInv : Prop :=
  ∀ (i : G.comp) (L0 : G.P.Tup), G.P.IsLatTup L0 →
    {ξ | ξ ∈ G.P.HtupW L0 ∧ InvAt G i L0 ξ} ⊆
      Submodule.span G.O {ξ | ξ ∈ G.P.HtupW L0 ∧ InvAt G i L0 ξ ∧ RatX G e ξ}
end Formalism.L2.G.Cmp


