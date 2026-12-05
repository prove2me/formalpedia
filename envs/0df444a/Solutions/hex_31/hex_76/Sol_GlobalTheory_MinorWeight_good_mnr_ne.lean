-- Prove2me | solution 1 for GlobalTheory.MinorWeight.good_mnr_ne
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:45:59.844524+00:00
-- url     : https://prove2.me/submissions/b6f8e004-45e4-46a2-9850-f7cee37e48cc

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_8a.hex_60.Thm_GlobalTheory_MinorWeight_Filt_bot
import Theorems.hex_af.hex_6a.Thm_GlobalTheory_MinorWeight_subs_mnr
import Theorems.hex_d2.hex_e7.Thm_GlobalTheory_MinorWeight_subs_varF_of_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem solution {τ ρ : D.what₂.Tau} (hρ : ρ ≠ τ) (p p₀ k : ℕ) (r : Fin k → ℕ) :
    ∃ e, Good τ p (mnr ρ p₀ k r : MvPolynomial (FVar D m n) ℂ) e := by
  refine ⟨0, fun c l hc _ => ?_, fun c _ _ => by simpa using Filt.bot τ _⟩
  rw [subs_mnr]
  simp [subs_varF_of_one c ρ (hc ρ hρ), mnr]
