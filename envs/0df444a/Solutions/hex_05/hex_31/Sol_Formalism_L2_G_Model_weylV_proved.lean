-- Prove2me | solution 1 for Formalism.L2.G.Model.weylV_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:45:40.008483+00:00
-- url     : https://prove2.me/submissions/baa5e749-c25a-4ee6-87d3-368e3a0b4592

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
import Theorems.hex_5d.hex_28.Thm_Formalism_L2_G_Model_weyl_dualWeyl
import Theorems.hex_17.hex_65.Thm_P2M_Formalism_L2_G_Model_finrank_tensor__af845b7a8643
import Theorems.hex_62.hex_fe.Thm_P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.L2.G.Model
theorem _root_.solution : Formalism.MainNotions.flipOneThree.WeylV := by
  intro Kf _ n' m lam0 hdom
  have hA : ∀ s, Antitone (lamAt lam0 s) := lamAt_antitone' lam0 hdom
  have hV : Vsp Kf lam0 = tensorLat Kf Kf fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s)) := by
    unfold Vsp
    congr 1
    funext s
    rw [if_pos (hA s)]
  show ((Module.finrank Kf (Vsp Kf lam0) : ℕ) : ℚ) = _
  rw [hV, finrank_tensor', Nat.cast_prod]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  have hmono : Antitone (nuOf (lamAt lam0 s)) := fun a b hab =>
    Int.toNat_le_toNat (by linarith [hA s hab])
  rw [weyl_dualWeyl Kf (m + 1) (nuOf (lamAt lam0 s)) hmono]
  have hnu : ∀ t, ((nuOf (lamAt lam0 s) t : ℕ) : ℚ) =
      ((lamAt lam0 s t : ℤ) : ℚ) - ((lamAt lam0 s (Fin.last m) : ℤ) : ℚ) := by
    intro t
    have h0 : 0 ≤ lamAt lam0 s t - lamAt lam0 s (Fin.last m) := sub_nonneg.mpr (hA s (Fin.le_last t))
    have h1 : ((nuOf (lamAt lam0 s) t : ℕ) : ℤ) = lamAt lam0 s t - lamAt lam0 s (Fin.last m) :=
      Int.toNat_of_nonneg h0
    exact_mod_cast h1
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
  split_ifs
  · rw [hnu, hnu]
    ring
  · rfl
end Formalism.L2.G.Model
