-- Prove2me | Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T08:12:39.178812+00:00
-- url     : https://prove2.me/theorems/b3d2d4c1-5b9f-53e6-a087-6acb80e191d1
-- title:
--   Prod Mem Span
-- statement:
--   Definitions and structural lemmas for Prod Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model
section One
variable {O Kf LL : Type} [CommRing O] [Field Kf] [Algebra O Kf] [Field LL] (e : LL →+* Kf)
end One
section All
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
def RatBasisAt (L : G.P.Tup) : Prop :=
  ∀ (v : Fin G.P.nV) (s : Fin (G.P.n' v)), ∃ g : GL (Fin (G.P.m + 1)) LL,
    extO G.O (G.P.ι v) (G.P.σ v) s.val (L v) =
      colSpan G.O ((g : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) LL).map e)
def RatBasis : Prop := ∀ L : G.P.Tup, G.P.IsLatTup L → RatBasisAt G e L
end All
end Formalism.L2.G.Cmp


