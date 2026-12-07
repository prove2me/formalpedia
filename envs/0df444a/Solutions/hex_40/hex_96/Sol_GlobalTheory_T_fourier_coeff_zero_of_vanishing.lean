-- Prove2me | solution 1 for GlobalTheory.T.fourier_coeff_zero_of_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:17.752473+00:00
-- url     : https://prove2.me/submissions/1f589483-0944-4781-8b38-49966ffeb2df

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6c.hex_e8.Thm_GlobalTheory_FourierIsolation_coeff_zero_eq_zero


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (n : ℕ) (a : (Fin n → E) → ℂ), Summable a → (∀ z : Fin n → AE F E, ∑' ξ : Fin n → E, ψ (Algebra.trace (AF F) (AE F E) (∑ i, incV F ξ i * z i)) * a ξ = 0) → a 0 = 0 := by
  first | exact @GlobalTheory.FourierIsolation.coeff_zero_eq_zero | exact GlobalTheory.FourierIsolation.coeff_zero_eq_zero | (intros; apply GlobalTheory.FourierIsolation.coeff_zero_eq_zero <;> assumption)
end _root_.GlobalTheory.T
