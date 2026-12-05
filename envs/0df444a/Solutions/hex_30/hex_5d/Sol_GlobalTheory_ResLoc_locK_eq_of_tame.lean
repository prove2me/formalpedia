-- Prove2me | solution 1 for GlobalTheory.ResLoc.locK_eq_of_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:50:23.47352+00:00
-- url     : https://prove2.me/submissions/70424593-d6c7-40ca-9841-ef8b05d43b3f

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_08.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdeleCharRestrictLocalUnitsResidueChar
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_ResLoc_val_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ResLoc
open GlobalTheory.IdemSupport Formalism.L2.JoinChr Formalism.L2.Host
namespace GlobalTheory.ResLoc
theorem _root_.solution {E : Type} [Field E] [NumberField E] (χ : HChar E) (P : HeightOneSpectrum (𝓞 E))
    (ht : χ.TameAt P) (k l : Eˣ) (hk : P.valuation E (k : E) = 1) (hl : P.valuation E (l : E) = 1)
    (h : P.valuation E ((k : E) - l) ≤ WithZero.exp (-1 : ℤ)) : χ.locK P k = χ.locK P l := by
  have h1 : χ.locK P (k * l⁻¹) = 1 := by
    refine ht (atFin P (k * l⁻¹)) ?_ ?_
    · change Valued.v (algebraMap E (P.adicCompletion E) ((k * l⁻¹ : Eˣ) : E)) = 1
      rw [val_alg, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hk, hl, inv_one, one_mul]
    · change Valued.v (algebraMap E (P.adicCompletion E) ((k * l⁻¹ : Eˣ) : E) - 1) ≤ _
      have e : ((k * l⁻¹ : Eˣ) : E) - 1 = ((k : E) - l) * (l : E)⁻¹ := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ l.ne_zero]
      rw [← map_one (algebraMap E (P.adicCompletion E)), ← map_sub, val_alg, e, map_mul, map_inv₀, hl, inv_one,
        mul_one]
      exact h
  rwa [map_mul, map_inv, mul_inv_eq_one] at h1
end GlobalTheory.ResLoc
