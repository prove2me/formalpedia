-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_isotropic_e8e4afe82bde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:08:12.253984+00:00
-- url     : https://prove2.me/submissions/2145fcdc-2204-4546-94d1-1993d957dd87

import Definitions.hex_0d.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfIsoAutCountGenus
import Definitions.hex_8d.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LiftsConjugateUnderStabilizer
import Theorems.hex_3d.hex_9e.Thm_Formalism_MainNotions_hT_swap_zero
import Theorems.hex_50.hex_05.Thm_Formalism_MainNotions_hT_zero_of_mem_X
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) : F0.X ≤ orth (hS D) F0.X := by
  intro y hy
  rw [Formalism.MainNotions.mem_orth_iff]
  intro x hx
  exact Formalism.MainNotions.hT_swap_zero (Formalism.MainNotions.hT_zero_of_mem_X F0
    (fun a => Formalism.MainNotions.hT_swap_zero (Formalism.MainNotions.hT_zero_of_mem_X F0 (fun b => F0.e_iso b a) x hx)) y hy)
end Formalism.MainNotions.BridgeLemma₂
