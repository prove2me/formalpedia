-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:22:26.561705+00:00
-- url     : https://prove2.me/submissions/028e1a19-912f-433d-8bcf-e476e0b9f536

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
import Theorems.hex_52.hex_7c.Thm_GlobalTheory_MomOne_SmallTranslate_hat_eval
import Theorems.hex_ae.hex_89.Thm_GlobalTheory_MomOne_SmallTranslate_constantCoeff_chart
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_MomOne_SmallTranslate_DT_hat
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution (M : Mdl q) (ω : ℂ_[q]) (p : ℂ) (hM : M.Ok) (hp : M.Small p) :
    hat M.ι (C ω * logS) (fun z => M.w (z + p)) =
      MvPolynomial.aeval ![hat M.ι (C ω * logS) (fun z => M.u (z + p)),
        hat M.ι (C ω * logS) (fun z => M.w (z + p))] (Peq M.W) ∧
    DT (hat M.ι (C ω * logS) (fun z => M.u (z + p))) =
      MvPolynomial.aeval ![hat M.ι (C ω * logS) (fun z => M.u (z + p)),
        hat M.ι (C ω * logS) (fun z => M.w (z + p))] (MvPolynomial.C ω * Pu M.W (M.ι M.c)) ∧
    DT (hat M.ι (C ω * logS) (fun z => M.w (z + p))) =
      MvPolynomial.aeval ![hat M.ι (C ω * logS) (fun z => M.u (z + p)),
        hat M.ι (C ω * logS) (fun z => M.w (z + p))] (MvPolynomial.C ω * Pw M.W (M.ι M.c)) := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := uw_elliptic_flow q M hM
  obtain ⟨hu, hw, -, -, -, hev⟩ := h p hp
  have ht : Filter.Tendsto (fun z : ℂ => z + p) (𝓝 0) (𝓝 p) := by
    have : Continuous (fun z : ℂ => z + p) := by fun_prop
    simpa using this.tendsto 0
  have hev' := (ht.eventually hev).filter_mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  have ha : AnalyticAt ℂ (fun z : ℂ => z + p) 0 := by fun_prop
  have hu' : AnalyticAt ℂ (fun z => M.u (z + p)) 0 := AnalyticAt.comp_of_eq hu ha (by simp)
  have hw' : AnalyticAt ℂ (fun z => M.w (z + p)) 0 := AnalyticAt.comp_of_eq hw ha (by simp)
  obtain ⟨h1, -⟩ := TaylorRead.hat_laws q M.ι _ (constantCoeff_chart ω)
  have e := hat_eval M.ι (constantCoeff_chart ω) hu' hw'
  have c2 : MvPolynomial.C (σ := Fin 2) (2 : ℂ_[q]) = 2 := rfl
  have c3 : MvPolynomial.C (σ := Fin 2) (3 : ℂ_[q]) = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← (e _).2]
    refine (h1 _ _ hw' (e _).1).2.2.1 (hev'.mono fun z hz => ?_)
    have := hz.1
    simpa [Peq, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow] using this
  · rw [DT_hat _ _ hu', map_mul, MvPolynomial.aeval_C, ← (e _).2]
    congr 1
    refine (h1 _ _ hu'.deriv (e _).1).2.2.1 (hev'.mono fun z hz => ?_)
    have := hz.2.1
    rw [deriv_comp_add_const]
    simp only [Pu, ← c2, ← c3]
    simpa [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sub, map_ofNat] using this
  · rw [DT_hat _ _ hw', map_mul, MvPolynomial.aeval_C, ← (e _).2]
    congr 1
    refine (h1 _ _ hw'.deriv (e _).1).2.2.1 (hev'.mono fun z hz => ?_)
    have := hz.2.2
    rw [deriv_comp_add_const]
    simp only [Pw, ← c2, ← c3]
    simpa [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_sub, map_ofNat] using this
end GlobalTheory.MomOne.SmallTranslate
