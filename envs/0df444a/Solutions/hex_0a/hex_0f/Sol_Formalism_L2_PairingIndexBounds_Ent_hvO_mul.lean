-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.hvO_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:09:28.864738+00:00
-- url     : https://prove2.me/submissions/f24a9187-512c-4d93-84d0-ac78864252d6

import Definitions.hex_19.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FinalTheorems
import Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
import Theorems.hex_6b.hex_0d.Thm_Formalism_L2_G_Pend_mul_catM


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
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (x : Fin n → ℕ → A) (y : Matrix (Fin n) (Fin n) A) (c : ℕ) (h : Fin c → ℕ) :
    hvO (mulC g x) (g * y) c h = g.det ^ c * hvO x y c h := by
  unfold hvO
  have : ∀ k : Fin c, (catM (h k) (g * y) (mulC g x)).det = g.det * (catM (h k) y x).det := by
    intro k
    rw [← mul_catM, Matrix.det_mul]
  rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end Formalism.L2.PairingIndexBounds.Ent
