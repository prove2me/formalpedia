-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:25:53.247812+00:00
-- url     : https://prove2.me/submissions/3efc3e80-84ad-4828-ae1f-3db71a89389c

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Type*} [CommRing R] {n : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution {L U M Z : Matrix (Fin n) (Fin n) R} (hL : IsLo L) (hU : IsUp U) (h : Z = L * M * U) :
    ∃ uL uU : Matrix (Fin n) (Fin n) R, (∀ a, uL a a = 1 ∧ uU a a = 1) ∧
      (∀ a b, a < b → uL a b = 0 ∧ uU b a = 0) ∧ Z = uL * M * uU :=
  ⟨L, U, fun a => ⟨hL.1 a, hU.1 a⟩, fun a b hab => ⟨hL.2 a b hab, hU.2 a b hab⟩, h⟩
end Formalism.L2.SG.Pf.AtPt
