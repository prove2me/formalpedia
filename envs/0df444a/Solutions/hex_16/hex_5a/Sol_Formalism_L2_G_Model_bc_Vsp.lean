-- Prove2me | solution 1 for Formalism.L2.G.Model.bc_Vsp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:43:06.419749+00:00
-- url     : https://prove2.me/submissions/a8e2ec17-4aca-4d06-86d1-7c40bef519a8

import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Definitions.hex_f5.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LPBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_1e.Thm_Formalism_L2_G_Model_bc_dualWeyl
import Theorems.hex_4a.hex_df.Thm_Formalism_L2_G_Model_bc_tensorLat
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone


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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {W Qq O Kf O' Kf' : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [Field Kf] [Algebra O Kf]
  [CommRing O'] [IsDomain O'] [Field Kf'] [Algebra O' Kf']
  (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (φ : O →+* O') (φK : Kf →+* Kf')
  (hφ : ∀ x : O, φK (algebraMap O Kf x) = algebraMap O' Kf' (φ x))
namespace Formalism.L2.G.Model
theorem _root_.solution {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant lam0) :
    BC (MvPolynomial.map φK) (Vsp Kf lam0) (Vsp Kf' lam0) := by
  unfold Vsp
  refine bc_tensorLat φK φK (fun _ => rfl) _ _ fun s => ?_
  have hanti := kp_lamAt_antitone lam0 hd s
  beta_reduce
  rw [if_pos hanti, if_pos hanti]
  exact bc_dualWeyl φK _ _ _
end Formalism.L2.G.Model
