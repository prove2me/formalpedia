-- Prove2me | solution 1 for GlobalTheory.ConjReading.parAt_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:27:56.76539+00:00
-- url     : https://prove2.me/submissions/2ec1e66b-4fed-4777-a3da-636f4600df1b

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Theorems.hex_a3.hex_5d.Thm_GlobalTheory_ConjReading_conj_conj
import Theorems.hex_ef.hex_f3.Thm_GlobalTheory_ConjReading_tauE_ne_conj
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_ConjReading_lab_exists
import Theorems.hex_41.hex_48.Thm_GlobalTheory_ConjReading_labE_conj
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_ConjReading_lab_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_f3.hex_e8.Thm_Formalism_IndefR_Mult_dualPar_dualPar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjReading
namespace GlobalTheory.ConjReading
theorem _root_.solution {D : D7} (W : HSp D) (σ : D.what₂.LL →+* ℂ) :
    Links.parAt W ((starRingEnd ℂ).comp σ) = fun ρ => dualPar (Links.parAt W σ ρ) := by
  funext ρ
  have hk : kapAt W ((starRingEnd ℂ).comp σ) ρ = kapAt W σ ρ := by unfold kapAt; rw [lab_conj]
  have hs : labE σ (lab σ ρ) = tauE D ρ ∨ labE σ (lab σ ρ) = (starRingEnd ℂ).comp (tauE D ρ) := by
    unfold lab; rw [dif_pos (lab_exists σ ρ)]; exact (lab_exists σ ρ).choose_spec
  unfold Links.parAt
  rw [hk, lab_conj, labE_conj]
  rcases hs with h | h
  · rw [h, if_neg (tauE_ne_conj D ρ).symm, if_pos rfl]
  · rw [h, conj_conj, if_pos rfl, if_neg (tauE_ne_conj D ρ).symm, dualPar_dualPar]
end GlobalTheory.ConjReading
