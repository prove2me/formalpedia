-- Prove2me | solution 1 for GlobalTheory.KerPhase.small_le_bigF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:03:01.142596+00:00
-- url     : https://prove2.me/submissions/f97b27fa-be0b-4a51-af25-f69226d99f33

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaPrimeIsAuxiliarySplitSquarefreeLevel
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleThetaSpanHasType
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelVectorMovedByRootsOfUnity
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfOrderDvd
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_0d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicFormEqRationalPhaseKernelSeries
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
open GlobalTheory.BigOn.Exp.SerBase
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KerPhase
variable {D : D7}
namespace GlobalTheory.KerPhase
theorem _root_.solution (D : D7) : (Formalism.L2.Host.embLL0 D).fieldRange ≤ (bigF D).toSubfield := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x : D.what₂.LL), rfl⟩
end GlobalTheory.KerPhase
