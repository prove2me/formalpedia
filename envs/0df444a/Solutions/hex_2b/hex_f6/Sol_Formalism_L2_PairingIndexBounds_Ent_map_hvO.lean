-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.map_hvO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:11:51.769986+00:00
-- url     : https://prove2.me/submissions/06535afc-9537-49d5-90e3-21ee159ceb7d

import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
import Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
import Theorems.hex_98.hex_57.Thm_Formalism_L2_G_Pend_map_catM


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
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {A A' : Type*} [CommRing A] [CommRing A']
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (f : A →+* A') {n : ℕ} (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ) :
    f (hvO x y c h) = hvO (fun a i => f (x a i)) (y.map f) c h := by
  unfold hvO
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_catM]
end Formalism.L2.PairingIndexBounds.Ent
