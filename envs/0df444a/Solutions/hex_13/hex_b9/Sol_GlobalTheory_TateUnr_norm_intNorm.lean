-- Prove2me | solution 1 for GlobalTheory.TateUnr.norm_intNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:11.060281+00:00
-- url     : https://prove2.me/submissions/28e53650-a8f7-4b2c-9318-c152312e7992

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_3e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedCompW
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_36.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAbsNormProduct
import Theorems.hex_eb.hex_d7.Thm_GlobalTheory_TateUnr_absNorm_eq_pow
import Theorems.hex_2f.hex_e7.Thm_GlobalTheory_TateUnr_intValuation_intNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open GlobalTheory.TateUnr
noncomputable section
open GlobalTheory GlobalTheory.TateUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.TateUnr
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v)
    (a : 𝓞 E) (ha : a ∈ w.asIdeal) (ha2 : a ∉ w.asIdeal ^ 2)
    (hao : ∀ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 F) = v → w' ≠ w → a ∉ w'.asIdeal) :
    ‖algebraMap F (Fv F v) ((Algebra.intNorm (𝓞 F) (𝓞 E) a : 𝓞 F) : F)‖ = ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  have e : ‖algebraMap F (Fv F v) ((Algebra.intNorm (𝓞 F) (𝓞 E) a : 𝓞 F) : F)‖ =
      ‖FinitePlace.embedding v ((Algebra.intNorm (𝓞 F) (𝓞 E) a : 𝓞 F) : F)‖ := rfl
  rw [e, FinitePlace.norm_embedding', HeightOneSpectrum.valuation_of_algebraMap, intValuation_intNorm h a ha ha2 hao,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, absNorm_eq_pow h]
  have t : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := -(w.asIdeal.inertiaDeg (𝓞 F) : ℤ)))) =
      -(w.asIdeal.inertiaDeg (𝓞 F) : ℤ) := rfl
  rw [t, NNReal.coe_zpow, zpow_neg, zpow_natCast]
  push_cast
  rfl
end GlobalTheory.TateUnr
