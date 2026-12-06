-- Prove2me | solution 1 for GlobalTheory.PureAtPlace.lc_Fv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:40.085848+00:00
-- url     : https://prove2.me/submissions/7c6cc19c-f2e1-40e5-b520-66655c761ebe

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingOpenSubgroupsFinite
import Definitions.hex_1f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateOpenSubgroupsFinite
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensors
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.PureAtPlace
variable {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type}
namespace GlobalTheory.PureAtPlace
theorem _root_.solution : LocallyCompactSpace (Fv F v) := by
  have hO : IsOpen (v.adicCompletionIntegers F : Set (Fv F v)) := Valued.isOpen_valuationSubring _
  have hC : IsCompact (v.adicCompletionIntegers F : Set (Fv F v)) :=
    isCompact_iff_compactSpace.2 (GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v)
  exact IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup hC (x := 0) (hO.mem_nhds (zero_mem _))
end GlobalTheory.PureAtPlace
