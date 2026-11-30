-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JW.SpPhi.ofN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:22:17.584482+00:00
-- url     : https://prove2.me/submissions/d0c29ba5-a1cd-43c6-a2da-0e31a370ead0

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
import Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
import Theorems.hex_1d.hex_c5.Thm_Formalism_RepresentationBoundsCohomology_JW_Phi_lc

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
namespace SpPhi
theorem _root_.solution (φs : As →+* As) (hφs : ∀ a i, jS (φs a) i = S.φ (jS a (pr i)))
    {b : Fin r → ι → D} (hb : BasisN W jS b) {x : ι → D} (hx : InN W x) :
    SpPhi W jS b (Phi W x) := by
  obtain ⟨c, hc⟩ := hb.span x hx
  refine ⟨fun l => φs (c l), ?_⟩
  rw [← Phi_lc φs hφs]
  exact congrArg _ hc
end SpPhi
end Formalism.RepresentationBoundsCohomology.JW
