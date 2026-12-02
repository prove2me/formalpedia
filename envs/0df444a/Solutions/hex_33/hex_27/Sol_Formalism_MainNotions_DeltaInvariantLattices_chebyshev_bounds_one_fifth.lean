-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.chebyshev_bounds_one_fifth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:30.546219+00:00
-- url     : https://prove2.me/submissions/a8c1274a-fbf0-4b08-87a5-3e0985ef7ab5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Theorems.hex_92.hex_92.Thm_Formalism_MainNotions_DeltaInvariantLattices_prismatic_comparison_local_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : adm1 D HW F :=
  prismatic_comparison_local_holds D.loc D.locA HW F
end Formalism.MainNotions.DeltaInvariantLattices
