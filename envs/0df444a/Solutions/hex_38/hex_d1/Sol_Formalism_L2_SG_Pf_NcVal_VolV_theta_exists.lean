-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.VolV.theta_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:13.351573+00:00
-- url     : https://prove2.me/submissions/d29a6e7a-1f3f-4a7b-8c0d-721b3b4d6f89

import Mathlib
import Definitions.hex_29.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_AbsVDetBigL
import Definitions.hex_5a.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_ThetaExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_cd.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_alg_mem
import Theorems.hex_41.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_mul_mem
import Theorems.hex_c1.hex_aa.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_sc_eq
import Theorems.hex_c7.hex_1b.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_trace_eq_add
import Theorems.hex_bc.hex_6d.Thm_P2M_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_inclR_mem__5dd9442d8d4b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.VolV
open Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.SG.Pf.NcVal.VolV
theorem _root_.solution (hinv : ∀ y, σ (σ y) = y) (hnt : ∃ x, σ x ≠ x) (hfin : Module.finrank F E = 2)
    (a t : 𝓞 E) (ht : σ (a : E) = (t : E)) (e : 𝓞 F)
    (he : ((a : E) - t) ^ 2 = algebraMap F E (e : F)) (hev : e ∉ v.asIdeal) :
    ∃ θ Δ : Fv F v ⊗[F] E, θ ∈ OEv (E := E) v ∧ Algebra.trace (Fv F v) (Fv F v ⊗[F] E) θ = 1 ∧
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) Δ = 0 ∧ Δ ≠ 0 := by
  have hst : σ (t : E) = a := by rw [← ht, hinv]
  have hTa : Algebra.trace F E ((a : E) - t) = 0 := by
    apply (algebraMap F E).injective
    rw [VolUTr.TrW.trace_eq_add σ hinv hnt hfin, map_sub, ht, hst, map_zero]
    ring
  have hTb : Algebra.trace F E ((a : E) * ((a : E) - t)) = e := by
    apply (algebraMap F E).injective
    rw [VolUTr.TrW.trace_eq_add σ hinv hnt hfin, map_mul, map_sub, ht, hst, ← he]
    ring
  set ev := algebraMap F (Fv F v) (e : F) with hevdef
  have hval : Valued.v ev = 1 := by
    have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞 F) v (algebraMap (𝓞 F) F e)
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.2 hev] at h
    exact h
  have he0 : ev ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact zero_ne_one hval
  have hinvm : ev⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hval, inv_one]
  have hθ1 : Algebra.trace (Fv F v) (Fv F v ⊗[F] E)
      (sc (E := E) v ev⁻¹ * inclR (F := F) (Fv F v) ((a : E) * ((a : E) - t))) = 1 := by
    rw [VolUTr.TrW.sc_eq, ← Algebra.smul_def, map_smul, PI.UnitaryGroupMassFormula.LocJacTyp.Sd.trace_inclR, hTb, smul_eq_mul,
      inv_mul_cancel₀ he0]
  refine ⟨sc (E := E) v ev⁻¹ * inclR (F := F) (Fv F v) ((a : E) * ((a : E) - t)),
    inclR (F := F) (Fv F v) ((a : E) - t), ?_, hθ1, ?_, ?_⟩
  · refine VolUTr.TrW.mul_mem v (VolUTr.TrW.alg_mem v hinvm) ?_
    have e1 : (((a * (a - t) : 𝓞 E)) : E) = (a : E) * ((a : E) - t) := by push_cast; ring
    rw [← e1]
    exact VolUTr.TrW.inclR_mem' (E := E) v (a * (a - t))
  · rw [PI.UnitaryGroupMassFormula.LocJacTyp.Sd.trace_inclR, hTa, map_zero]
  · intro h0
    rw [show inclR (F := F) (Fv F v) ((a : E) * ((a : E) - t)) =
        inclR (F := F) (Fv F v) (a : E) * inclR (F := F) (Fv F v) ((a : E) - t) from map_mul _ _ _, h0,
      mul_zero, mul_zero, map_zero] at hθ1
    exact zero_ne_one hθ1
end Formalism.L2.SG.Pf.NcVal.VolV
