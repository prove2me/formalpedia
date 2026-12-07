-- Prove2me | solution 2 for Formalism.GM.gammaIntegralityLemmas.tieF_eq_FT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:23.379155+00:00
-- url     : https://prove2.me/submissions/72fe9b0d-b256-4335-9a53-daee8f5f0a89

import Definitions.hex_03.hex_f9.Def_Formalism_MahlerMeasure_GamInt
import Mathlib
import Definitions.hex_93.hex_dc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.gammaIntegralityLemmas
open MvPolynomial Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {σ : Type} [DecidableEq σ] {r : ℕ} (w e : Fin r → σ)
theorem solution : Formalism.GM.tieF w e = (FT (p := p) w e Finset.univ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
