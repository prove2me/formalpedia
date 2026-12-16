-- Prove2me | solution 1 for GlobalTheory.RowReal.gramAt_negSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:43:40.494907+00:00
-- url     : https://prove2.me/submissions/03c0b2e9-442d-4563-b461-9a10f50bef98

import Mathlib
import Definitions.hex_ca.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqConjOfInFrame
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteNodeCartanOrthonormalBasisAllPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_e8.hex_6a.Thm_GlobalTheory_ChiGrid_negSp_gram
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowReal
theorem _root_.solution (V : HSp D) (ρ : D.what₂.Tau) : gramAt D (negSp V) ρ = -gramAt D V ρ := by
  unfold gramAt
  rw [negSp_gram]
  exact Matrix.map_neg _ (map_neg (tauE D ρ)) _
end GlobalTheory.RowReal
