-- Prove2me | solution 1 for Formalism.L2.G.Cmp.natAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:19:14.986438+00:00
-- url     : https://prove2.me/submissions/a091fcf5-1cbd-4cf7-9bf0-9aaf1804ab58

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_ef.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MapNatActR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms MvPolynomial Matrix
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (A : ∀ v, GL (Fin (P.m + 1)) (P.Qq v)) :
    P.natAct A = natActR P Kf (fun v s => gPosGL P v s (A v)) := by
  rfl
end Formalism.L2.G.Cmp
