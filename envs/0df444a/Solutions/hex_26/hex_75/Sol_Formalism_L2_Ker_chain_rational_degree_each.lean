-- Prove2me | solution 1 for Formalism.L2.Ker.chain_rational_degree_each
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:17:31.795115+00:00
-- url     : https://prove2.me/submissions/caae7f58-0985-4215-96a6-72de172f9397

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_8c.hex_75.Thm_Formalism_L2_Ker_chain_rational_degree_of_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution : StepsRatStepDeg := by
  intro D L hT Gi Gl K Y cX ex t W hF hC hW u μ hU i hi
  have e : stepDeg W (t.word u) i = fun τ => ∑ r, nuT D u i (t.seam.iT τ) r := funext fun τ => hW u i hi τ
  rw [e]
  exact chain_rational_degree_of_cosets D L hT Gi Gl K Y cX ex t hF hC u μ hU i hi
end Formalism.L2.Ker
