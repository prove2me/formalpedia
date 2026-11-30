-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.Phi_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:56:14.456694+00:00
-- url     : https://prove2.me/submissions/494d88f2-0a21-4fcc-b95b-a06c8325e3a6

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_4b.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_JW_Phi_smul
import Theorems.hex_8d.hex_01.Thm_Formalism_RepresentationBoundsCohomology_JW_Phi_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}
namespace Formalism.RepresentationBoundsCohomology.JW
theorem _root_.solution (φs : As →+* As) (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    (b : Fin r → ι → D) (c : Fin r → As) :
    Phi W (lc jS b c) = lc jS (fun l => Phi W (b l)) (fun l => φs (c l)) := by
  rw [lc, Phi_sum, lc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Phi_smul]
  congr 1
  funext i
  exact (hφs _ _).symm
end Formalism.RepresentationBoundsCohomology.JW
