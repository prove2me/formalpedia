-- Prove2me | solution 1 for GlobalTheory.LocMod.pi_e_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:25:24.308149+00:00
-- url     : https://prove2.me/submissions/84ff0f0c-6c0f-4c4c-8dcd-b028dfea8c98

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_bd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulIdemSumEqZeroOfNotMemStatement
import Definitions.hex_9f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHomCompletionStableSplitIdempotenStatement
import Definitions.hex_cf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfEqOfEqOnRationalStatement
import Definitions.hex_ca.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelStandardLatticeValuesAreThetaStatement
import Definitions.hex_fe.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatTensorHalfAddPlaceIdempotentStatement
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLocalModelTensorWithHalfFunctionStatement
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelTensorIntegralIndicatorStatement
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIntegralMatrixIndicatorMemSchwartzBruhStatement
import Definitions.hex_0e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalDatumThetaFactorsPlaceByPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod
namespace GlobalTheory.LocMod
theorem _root_.solution {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : Place D k) : p.π p.e = 1 := by
  have h := p.ι_π 1
  rw [map_one, mul_one] at h
  rw [← h, p.π_ι]
end GlobalTheory.LocMod
