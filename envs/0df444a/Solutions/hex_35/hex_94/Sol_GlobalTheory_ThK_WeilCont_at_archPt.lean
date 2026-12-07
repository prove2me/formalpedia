-- Prove2me | solution 1 for GlobalTheory.ThK.WeilCont.at_archPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:45.644424+00:00
-- url     : https://prove2.me/submissions/cf5a435f-049d-4369-975c-30b5d1793bbd

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_78.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartzStatement
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBoundedStatement
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendstoStatement
import Definitions.hex_0f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuous
import Theorems.hex_05.hex_c7.Thm_GlobalTheory_HeisSchA_at_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.WeilCont
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThK.WeilCont
theorem _root_.solution (y : κ → mixedEmbedding.mixedSpace F) : At (evI F) (archPt y) :=
  fun u hu => funext fun i => GlobalTheory.HeisSchA.at_mk _ u hu
end GlobalTheory.ThK.WeilCont
