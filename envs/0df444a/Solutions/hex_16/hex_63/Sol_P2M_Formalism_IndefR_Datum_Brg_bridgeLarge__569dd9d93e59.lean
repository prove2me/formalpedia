-- Prove2me | solution 1 for P2M_Formalism_IndefR_Datum_Brg_bridgeLarge__569dd9d93e59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:35.362631+00:00
-- url     : https://prove2.me/submissions/21b3f39e-6054-44c1-8190-70c87595760a

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Theorems.hex_2b.hex_1f.Thm_Formalism_IndefR_Datum_Brg_bridgeLarge
import Theorems.hex_1c.hex_68.Thm_Formalism_IndefR_Datum_Brg_star_purely_imaginary_eq_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Datum.Brg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Datum.Brg
theorem _root_.solution : BridgeLarge D := bridgeLarge star_purely_imaginary_eq_neg
end Formalism.IndefR.Datum.Brg
