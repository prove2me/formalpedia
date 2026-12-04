-- Prove2me | solution 1 for Formalism.IndefR.Eqv.PhiM_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:27:56.780965+00:00
-- url     : https://prove2.me/submissions/fbaf913b-f68f-4bc4-bb11-c92bc9f52e7b

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_84.Thm_Formalism_IndefR_PHeisFC_cE_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (m n : ℕ) (e : Matrix (Fin m) (Fin n) D.host.E) (i j k) :
    PhiM m n (e.map (incA D)) i j k =
      algebraMap D.host.F (AF D.host.F) ((Module.finBasis D.host.F D.host.E).repr (e i j) k) := by
  show cE D.host.F D.host.E (incA D (e i j)) k = _
  exact cE_tmul (e i j) k
end Formalism.IndefR.Eqv
