-- Prove2me | Definitions.hex_3a.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:25:33.903398+00:00
-- url     : https://prove2.me/theorems/3a366e75-9e9f-50f7-ae45-b54feba6e46d
-- title:
--   MRat Span Of E
-- statement:
--   Definitions and structural lemmas for MRat Span Of E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfE.lean

import Definitions.hex_3c.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RatActGOf
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {E LL : Type} [Field E] [Field LL] (e : LL →+* G.Kf)
  (iw : ∀ v : Fin G.P.nV, E →+* G.P.Qq v) (t : ∀ v : Fin G.P.nV, Fin (G.P.n' v) → E →+* LL)
def PosCompat : Prop :=
  ∀ (v : Fin G.P.nV) (s : Fin (G.P.n' v)) (x : E), e (t v s x) = G.P.ι v ((G.P.σ v ^ s.val) (iw v x))
def ActE : Prop :=
  ∀ (i : G.comp) (γ : (G.lev i).Γ), ∃ a : GL (Fin (G.P.m + 1)) E,
    ∀ v, (G.lev i).act v γ = Matrix.GeneralLinearGroup.map (iw v) a
def ChiRat : Prop :=
  ∀ (i : G.comp) (γ : (G.lev i).Γ), ∃ a : LL, e a = algebraMap G.O G.Kf ((G.lev i).χ γ : G.O)
def RatTup : Prop :=
  ∀ L : G.P.Tup, G.P.IsLatTup L → ∃ a : GL (Fin (G.P.m + 1)) E,
    ∀ v, L v = colSpan (G.P.W v) ((a : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) E).map (iw v))
end Formalism.L2.G.Cmp


