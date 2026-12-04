-- Prove2me | solution 1 for GlobalTheory.JetAlg.X_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:20:21.165409+00:00
-- url     : https://prove2.me/submissions/adfeed60-638a-44f6-b43d-c2f563b26484

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
theorem solution {σ : Type} (v : σ) : (X v : MvPolynomial σ ℂ) ∈ algPol σ := by
  exact ⟨MvPolynomial.X v, MvPolynomial.map_X _ _⟩
