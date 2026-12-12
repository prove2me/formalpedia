-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.lat0IsLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:52:43.197688+00:00
-- url     : https://prove2.me/submissions/84cbebf2-7a69-4cb3-bcb5-ca7a5a58a3bd

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Definitions.hex_7b.hex_13.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_ZeroInjectionMemFourthPower
import Theorems.hex_e7.hex_17.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_isLat_powLat
import Theorems.hex_6a.hex_bf.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_isLat_lamM
import Theorems.hex_5a.hex_45.Thm_Formalism_L2_Ker_Cd_Lat0
import Theorems.hex_35.hex_6a.Thm_Formalism_L2_Ker_Lat0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Cd.Base D cc δ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (N N' : ℕ) : Lat0IsLat B N N' := by
  unfold Lat0IsLat La0
  rw [Formalism.L2.Ker.Cd.Lat0 (D := D) (N := N) (N' := N') cc δ]
  exact isLat_powLat _ (isLat_lamM hS) N N'
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
