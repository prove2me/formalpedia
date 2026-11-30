-- Prove2me | Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:30:55.383679+00:00
-- url     : https://prove2.me/theorems/d1039e17-846b-45d7-928b-f0e283dc7fd4
-- title:
--   Det Of Col Span Eq
-- statement:
--   Definitions and structural lemmas for Det Of Col Span Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetOfColSpanEq.lean

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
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
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
section Local
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
def ordP (p : ℕ) (x : Qq) : ℤ := by
  classical exact if h : ∃ n : ℤ, ∃ u : Wˣ, x = algebraMap W Qq u * (p : Qq) ^ n then h.choose else 0
def lenLat (p : ℕ) {k : ℕ} (L : Submodule W (Fin k → Qq)) : ℤ := by
  classical exact if h : IsLattice W L then -ordP W p h.choose.det else 0
variable {W}
end Local
section Global
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def len (v : X.Pl) (j : ℕ) (L : (X.Pj j).Tup) : ℤ :=
  lenLat ((X.Pj j).W (X.vJ j v)) p (L (X.vJ j v))
end Global
end Formalism.L2.G.Pend


