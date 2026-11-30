-- Prove2me | Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:57.742064+00:00
-- url     : https://prove2.me/theorems/0e27a029-dd2f-5e90-90a4-334c80a19833
-- title:
--   Subst Dtop
-- statement:
--   Definitions and structural lemmas for Subst Dtop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
def pmat (R : Type) [CommRing R] {n' r k : ℕ} (hrk : r ≤ k) (A : Fin r → Fin n') (P : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) (MvPolynomial (TV n' k) R) :=
  Matrix.of fun l i : Fin r => X (A l, Fin.castLE hrk i) ^ P l
section Fac
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  {r k : ℕ}
end Fac
end Formalism.MainNotions.TestSideCounting


