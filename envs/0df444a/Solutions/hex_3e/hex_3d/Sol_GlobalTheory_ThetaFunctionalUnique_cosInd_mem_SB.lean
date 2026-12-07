-- Prove2me | solution 1 for GlobalTheory.ThetaFunctionalUnique.cosInd_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:13:56.456985+00:00
-- url     : https://prove2.me/submissions/442f6bf5-5980-458a-a8a8-96f772a2cf10

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeTranslationInvariantStatement
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeFourierInvariantStatement
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproxScaledStatement
import Definitions.hex_ba.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledIndicatorCosetSumStatement
import Definitions.hex_11.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumIndicatorNonzeroStatement
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledCosetIndicatorSchwartzStatement
import Definitions.hex_d8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalArchimedeanFactor
import Theorems.hex_a1.hex_6d.Thm_GlobalTheory_T_scaled_coset_indicator_schwartz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaFunctionalUnique
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThetaFunctionalUnique
theorem _root_.solution {a : F} (ha : a ≠ 0) (r : κ → FiniteAdeleRing (𝓞 F) F) :
    cosInd F κ a r ∈ SB (κ → FiniteAdeleRing (𝓞 F) F) :=
  GlobalTheory.T.scaled_coset_indicator_schwartz F κ a ha r
end GlobalTheory.ThetaFunctionalUnique
