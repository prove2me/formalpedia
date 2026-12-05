-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.isDS_of_flip
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:49.546835+00:00
-- url     : https://prove2.me/submissions/ebcbfe58-e17c-4a71-a46d-1c7a77e15ef7

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_33.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlipUSymmCont
import Definitions.hex_50.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDec
import Theorems.hex_d8.hex_4e.Thm_GlobalTheory_CompanionTheory_NegDS_isDS_flip

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {m : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution {ε : Fin m → Bool} {lam : Fin m → ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {σ : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)} (h : IsDS (fun a => !ε a) lam σ) : IsDS ε lam σ := by
  have h2 := GlobalTheory.CompanionTheory.NegDS.isDS_flip m K (fun a => !ε a) lam σ h
  simp only [Bool.not_not] at h2
  exact h2
