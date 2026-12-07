-- Prove2me | solution 1 for GlobalTheory.LagrForm.fstH_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:31.127826+00:00
-- url     : https://prove2.me/submissions/b60cec59-f23b-46ef-ad5d-3cc5be716887

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_6e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeDistributionContinuous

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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LagrForm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {r : ℕ}
namespace GlobalTheory.LagrForm
theorem _root_.solution (a : AF F) : fstH F a = a.1 := rfl
end GlobalTheory.LagrForm
