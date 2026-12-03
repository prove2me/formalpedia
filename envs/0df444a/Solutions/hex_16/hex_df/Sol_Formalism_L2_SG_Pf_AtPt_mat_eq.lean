-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AtPt.mat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:51:09.275288+00:00
-- url     : https://prove2.me/submissions/af49ee15-f7f0-45f3-bb7f-fa9d7b968214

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
variable {Fp K : Type} [Field Fp] [CommRing K] [Algebra Fp K] (e : K ≃ₐ[Fp] Fp × Fp)
variable {n : ℕ}
namespace Formalism.L2.SG.Pf.AtPt
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) K} (h1 : A.map (p1 e) = B.map (p1 e))
    (h2 : A.map (p2 e) = B.map (p2 e)) : A = B := by
  ext a b
  apply e.injective
  exact Prod.ext (congrFun (congrFun h1 a) b) (congrFun (congrFun h2 a) b)
end Formalism.L2.SG.Pf.AtPt
