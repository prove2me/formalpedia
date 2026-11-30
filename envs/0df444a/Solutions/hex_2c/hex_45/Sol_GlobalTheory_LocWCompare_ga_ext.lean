-- Prove2me | solution 1 for GlobalTheory.LocWCompare.ga_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:27:24.625793+00:00
-- url     : https://prove2.me/submissions/e6a99e50-454f-4c5f-af45-33c59ae61ff0

import Mathlib
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_basConj_fix
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom basConj basConj_fix omTens pairAut realFac htStd IsFinK)
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D}
namespace GlobalTheory.LocWCompare
theorem _root_.solution {g h : GA D V} (e : mt V g = mt V h) : g = h :=
  Subtype.ext (Units.ext e)
end GlobalTheory.LocWCompare
