-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:14:21.789283+00:00
-- url     : https://prove2.me/submissions/1f8143a4-1dee-4098-b1b6-85e705b27fb0

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Theorems.hex_f4.hex_d6.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_frFac
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
section Gen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
end Gen
section Loc
variable {D : D7}
private theorem isUnit_sgnP (p : PlF D) (a : Fin (D.R.rS + 1)) : IsUnit (sgnP D p a) := by
  unfold sgnP
  split
  · exact IsUnit.map _ (Prod.isUnit_iff.2 ⟨isUnit_one.neg.pow _, isUnit_one⟩)
  · exact isUnit_one
end Loc
end Formalism.L2.SG.Pf.ScalarFramePf
namespace Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
section Transfer
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
end Transfer
end Formalism.L2.SG.Pf.ScalarFramePf
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
variable {D : D7}
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (Z : LocDat D) (p : PlF D) (a : Fin (D.R.rS + 1)) : IsUnit (sF' Z p a) := by
  unfold sF'
  refine IsUnit.mul ?_ (isUnit_frFac Z p a)
  unfold sgnP'
  split
  · exact isUnit_sgnP p a
  · exact isUnit_one.neg.pow _
end Formalism.L2.SG.Pf.ScalarFramePf
