-- Prove2me | Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:10:22.597887+00:00
-- url     : https://prove2.me/theorems/804f48df-51c2-568c-b479-1beed9a9249a
-- title:
--   MRat Span Of
-- statement:
--   Definitions and structural lemmas for MRat Span Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOf.lean

import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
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
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
def RatX (ξ : G.P.Xsp) : Prop := ∃ Q : MvPolynomial _ LL, MvPolynomial.map e Q = ξ
def RatActG : Prop := ∀ (i : G.comp) (γ : (G.lev i).Γ) (ξ : G.P.Xsp), RatX G e ξ →
  RatX G e (((G.lev i).χ γ : G.O) • (G.lev i).actX γ ξ)
def HRat : Prop := ∀ L : G.P.Tup, G.P.IsLatTup L →
  G.P.HtupW L ≤ Submodule.span G.O {ξ | ξ ∈ G.P.HtupW L ∧ RatX G e ξ}
end Formalism.L2.G.Cmp


