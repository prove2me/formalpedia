-- Prove2me | solution 1 for LateralTheory.E.GluePf.pull_inj_of_initial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:05.133141+00:00
-- url     : https://prove2.me/submissions/e5abc807-8661-491b-b3b5-6705ff9a4cee

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf
namespace LateralTheory.E.GluePf
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {X Y : Scheme.{0}} (hX : IsInitial X) (f : Y ⟶ X) (n : ℤ)
    (x : H R (sch.obj X) F n) (hx : pull R (sch.map f) F n x = 0) : x = 0 := by
  have e : hX.to Y ≫ f = 𝟙 X := hX.hom_ext _ _
  have : x = pull R (sch.map (hX.to Y ≫ f)) F n x := by rw [e, CategoryTheory.Functor.map_id, pull_id]
  rw [this, Functor.map_comp, pull_comp, hx, map_zero]
end LateralTheory.E.GluePf
