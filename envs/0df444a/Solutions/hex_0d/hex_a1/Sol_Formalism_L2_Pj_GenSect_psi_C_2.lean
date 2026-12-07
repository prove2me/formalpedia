-- Prove2me | solution 2 for Formalism.L2.Pj.GenSect.psi_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:33.516851+00:00
-- url     : https://prove2.me/submissions/abd0287b-c06a-45b5-b99b-0f76e9f5907b

import Mathlib
import Definitions.hex_af.hex_84.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSectA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenSect
open MvPolynomial
open scoped TensorProduct
variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (D m : ℕ)
variable {K Ω D m}
theorem solution (x : Fin m → Ω) (j₀ : Fin m) (a : Ω) :
    psi (D := D) x j₀ (C a) = C a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
