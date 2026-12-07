-- Prove2me | solution 1 for GlobalTheory.LagrForm.continuous_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:15:03.550264+00:00
-- url     : https://prove2.me/submissions/077d29e2-3c24-45d6-905b-fb78d2a1594e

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
theorem _root_.solution (u : Fin r → (κ → F) × (κ → F)) : Continuous (sc u) := by
  unfold sc Xv
  fun_prop
end GlobalTheory.LagrForm
