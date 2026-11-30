-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.hQX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:02.5337+00:00
-- url     : https://prove2.me/submissions/dc464453-2efe-4db9-846f-ce31e6611c01

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Definitions.hex_ce.hex_fc.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_RowActSrcN
import Theorems.hex_fd.hex_99.Thm_Formalism_L2_PairingIndexBounds_Ent_HgX_map
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_28.hex_50.Thm_Formalism_L2_PairingIndexBounds_Ent_weyl_complement_det_coeff_span
import Theorems.hex_a4.hex_d1.Thm_Formalism_L2_PairingIndexBounds_Ent_weyl_lattice_det_coeff_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (hS : XShape) (j : ℕ) (b : BX X) :
    (weyl X.G.O (NJ X j) (NJ X j) le_rfl (nuM X j b)).map (toK X.G.O X.G.Kf) ≤
      Submodule.span X.G.O (Set.range fun m => coeff m (HgX X X.G.Kf j b)) := by
  obtain ⟨h1, -, hanti, hle, -, -, -, -, -, -⟩ := hS p X j b
  rw [h1]
  have key : weyl X.G.O (NJ X j) (NJ X j) le_rfl (nuS X j b) ≤
      Submodule.span X.G.O (Set.range fun m => coeff m (HgX X X.G.O j b)) := by
    by_cases ho : IsOddPos b.2
    · have hn : nuS X j b = fun t => cX X j b - muX X j (NJ X j) b t.rev := if_pos ho
      unfold HgX
      rw [if_pos ho, hn]
      exact weyl_complement_det_coeff_span X.G.O (NJ X j) _ (hanti _) _ (hle _)
    · have hn : nuS X j b = fun t => muX X j (NJ X j) b t - eX X j b := if_neg ho
      unfold HgX
      rw [if_neg ho]
      refine weyl_lattice_det_coeff_span X.G.O (NJ X j) (nuS X j b) ?_ _ _ ?_
      · rw [hn]
        exact fun a c hac => Nat.sub_le_sub_right (hanti _ hac) _
      · rw [hn]
        exact fun t => (Nat.sub_le _ _).trans (hle _ t)
  refine (Submodule.map_mono key).trans ?_
  rw [Submodule.map_span, ← Set.range_comp]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  refine ⟨m, ?_⟩
  show _ = map (algebraMap X.G.O X.G.Kf) (coeff m (HgX X X.G.O j b))
  rw [← HgX_map X X.G.O X.G.Kf (algebraMap X.G.O X.G.Kf) j b]
  exact coeff_map _ _ _
end Formalism.L2.PairingIndexBounds.Ent
