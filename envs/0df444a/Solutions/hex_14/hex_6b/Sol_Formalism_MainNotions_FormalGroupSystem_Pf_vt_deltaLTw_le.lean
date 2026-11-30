-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vt_deltaLTw_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:22:59.488651+00:00
-- url     : https://prove2.me/submissions/cb595dc0-051d-4129-a627-aa7fe68fb652

import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Theorems.hex_73.hex_d0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vt_nuOf_antitone
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (O Kf : Type) [CommRing O] [Field Kf] [Algebra O Kf] (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (hlam : Antitone lam) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) :
    deltaLTw O Kf m lam g ≤ nablaLTw O Kf m lam g := by
  unfold deltaLTw nablaLTw
  apply Submodule.map_mono
  unfold deltaL nablaL
  apply Submodule.comap_mono
  apply Submodule.map_mono
  exact weylLeDual O (m + 1) (m + 1) le_rfl (nuOf lam) (vt_nuOf_antitone hlam)
end Formalism.MainNotions.FormalGroupSystem.Pf
