-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom.mt_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:48.375318+00:00
-- url     : https://prove2.me/submissions/9334450d-b234-4b60-84de-7d8090ff10ed

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom
variable {V : HSp D} (s : ConjIsom V)
namespace GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom
theorem _root_.solution (g : GA D V) : mt V (s.aut g) =
    s.PA.val * cM (mt V g) * (s.PA⁻¹).val := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures.ConjIsom
