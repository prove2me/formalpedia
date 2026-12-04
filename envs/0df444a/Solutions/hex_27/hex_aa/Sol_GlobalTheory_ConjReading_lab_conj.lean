-- Prove2me | solution 1 for GlobalTheory.ConjReading.lab_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:36:05.639134+00:00
-- url     : https://prove2.me/submissions/81635077-96d9-4a98-ad4d-f3fcb8d3b9d3

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Theorems.hex_a3.hex_5d.Thm_GlobalTheory_ConjReading_conj_conj
import Theorems.hex_5c.hex_3d.Thm_GlobalTheory_ConjReading_lab_exists
import Theorems.hex_41.hex_48.Thm_GlobalTheory_ConjReading_labE_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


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
theorem _root_.solution {D : D7} (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau) : lab ((starRingEnd ℂ).comp σ) ρ = lab σ ρ := by
  have e : (fun τ => labE ((starRingEnd ℂ).comp σ) τ = tauE D ρ ∨
      labE ((starRingEnd ℂ).comp σ) τ = (starRingEnd ℂ).comp (tauE D ρ)) =
      fun τ => labE σ τ = tauE D ρ ∨ labE σ τ = (starRingEnd ℂ).comp (tauE D ρ) := by
    funext τ
    rw [labE_conj]
    refine propext ⟨?_, ?_⟩
    · rintro (h | h)
      · right; rw [← h, conj_conj]
      · left; rw [← conj_conj (labE σ τ), h, conj_conj]
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, conj_conj]
  unfold lab
  rw [dif_pos (lab_exists _ ρ), dif_pos (lab_exists σ ρ)]
  congr 1
end GlobalTheory.ConjReading
