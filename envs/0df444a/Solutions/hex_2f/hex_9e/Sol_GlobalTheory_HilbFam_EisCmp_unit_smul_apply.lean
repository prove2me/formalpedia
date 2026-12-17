-- Prove2me | solution 1 for GlobalTheory.HilbFam.EisCmp.unit_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:19:27.457579+00:00
-- url     : https://prove2.me/submissions/dac384ce-a989-4c4e-ab6d-a8ea15c6f868

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open NumberField UpperHalfPlane
open scoped Classical MatrixGroups nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

theorem solution (ε : (𝓞 F)ˣ) (v : Fin 2 → F) (i : Fin 2) : (ε • v) i = ((ε : 𝓞 F) : F) * v i := by
  first
  | (aesop; done)
  | (simp; done)
  | omega
  | (norm_num; done)
  | positivity
  | decide
