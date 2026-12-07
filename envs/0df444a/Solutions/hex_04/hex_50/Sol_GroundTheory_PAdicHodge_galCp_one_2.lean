-- Prove2me | solution 2 for GroundTheory.PAdicHodge.galCp_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:55.12402+00:00
-- url     : https://prove2.me/submissions/ba46b9d2-1345-4390-9db4-0c92c850e03d

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open UniformSpace Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem solution : galCp (1 : Gal(PadicAlgCl p/K)) = RingEquiv.refl ℂ_[p] := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
