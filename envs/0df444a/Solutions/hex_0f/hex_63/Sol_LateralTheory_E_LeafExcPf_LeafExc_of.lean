-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.LeafExc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:07.821915+00:00
-- url     : https://prove2.me/submissions/d911f2e2-b85c-4d53-b89d-6f85835fe49b

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution (hRel : LeafRel) (hMono : LeafMono) (hSq : LeafSq) (hCone : LeafConePush) : LeafExc := by
  intro hA1 R _ F c U E' E f _ g h1 h2
  unfold Conn
  rw [hRel R F c, hRel R F c]
  have hsq : (chains R).map (pullback.snd f g) ≫ (chains R).map g =
      (chains R).map (pullback.fst f g) ≫ (chains R).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  have key := hCone hA1 R F _ _ _ _ hsq (fun n => hMono R _ n) (fun n => hMono R f n) (hSq R f g h1 h2)
  constructor
  · intro h n hn; exact (key n).2 (h n hn)
  · intro h n hn; exact (key n).1 (h n hn)
end LateralTheory.E.LeafExcPf
