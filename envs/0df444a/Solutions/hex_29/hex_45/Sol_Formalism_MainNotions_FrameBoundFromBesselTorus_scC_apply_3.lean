-- Prove2me | solution 3 for Formalism.MainNotions.FrameBoundFromBesselTorus.scC_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:46.451852+00:00
-- url     : https://prove2.me/submissions/c57b6df0-ce7d-4da4-b563-935b7392ba21

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
theorem solution {P : Type*} [Fintype P] (lam : P → ℝ) (v : P → ℂ) (p : P) :
    scC lam v p = ((lam p : ℝ) : ℂ) * v p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
