-- Prove2me | solution 1 for GlobalTheory.WhitCols.whit_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:21:14.451987+00:00
-- url     : https://prove2.me/submissions/4243d64c-fe95-48de-bd7e-7a54e4eac9dc

import Mathlib
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_d2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverage
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
import Definitions.hex_9c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalWhittakerCoeffEqIteratedColumnTransform
import Theorems.hex_45.hex_28.Thm_GlobalTheory_WhitCols_colT_partialCoeff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_80.hex_72.Thm_GlobalTheory_CuspGeneric_whit_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
open scoped ENNReal NNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.WhitCols
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.WhitCols
theorem _root_.solution {m : ℕ} {f : GA E (m + 1) → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ mirU E (m + 1) 0, ∀ g, f (ratGL E (m + 1) γ * g) = f g) :
    ∀ i, i ≤ m → GlobalTheory.CuspGeneric.whit (GlobalTheory.StdCharConductor.psi E) i (partialCoeff f (i + 1)) = partialCoeff f 1
  | 0, _ => rfl
  | i + 1, hi => by
    rw [GlobalTheory.CuspGeneric.whit_succ, colT_partialCoeff hc hf (by omega : i + 1 < m + 1),
      solution hc hf i (by omega)]
end GlobalTheory.WhitCols
