-- Prove2me | solution 1 for GlobalTheory.SiegelLagr.firstHalf_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:18.15911+00:00
-- url     : https://prove2.me/submissions/dee437c3-4cd6-4bbc-8189-f7b786165f5f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniqueness
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalFStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_c4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaSliceIntegrableStatement
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctional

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SiegelLagr
namespace GlobalTheory.SiegelLagr
theorem _root_.solution {F : Type} [Field F] {κ : Type} [Fintype κ] (h : Matrix (κ ⊕ κ) (κ ⊕ κ) F)
    (w : (κ → F) × (κ → F)) : firstHalf h w = (h *ᵥ Sum.elim w.1 w.2) ∘ Sum.inl := rfl
end GlobalTheory.SiegelLagr
