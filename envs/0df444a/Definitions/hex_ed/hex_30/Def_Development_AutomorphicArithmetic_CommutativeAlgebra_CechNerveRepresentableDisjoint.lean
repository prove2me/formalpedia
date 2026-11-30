-- Prove2me | Definitions.hex_ed.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CechNerveRepresentableDisjoint
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CechNerveRepresentableDisjoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:45.718954+00:00
-- url     : https://prove2.me/theorems/ed308774-2e49-5aab-aacb-8ac62af913be
-- title:
--   Cech Nerve Representable Disjoint
-- statement:
--   Definitions and structural lemmas for Cech Nerve Representable Disjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CechNerveRepresentableDisjoint.lean

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut
def lvlIso {V Y : Scheme.{0}} (f : V ⟶ Y) (p : ℕ) :
    yoneda.obj (widePullback Y (fun _ : Fin (p + 1) => V) (fun _ => f)) ≅
      widePullback (yoneda.obj Y) (fun _ : Fin (p + 1) => yoneda.obj V)
        (fun _ => yoneda.map f) :=
  preservesLimitIso yoneda (WidePullbackShape.wideCospan Y (fun _ : Fin (p + 1) => V) (fun _ => f)) ≪≫
    HasLimit.isoOfNatIso (WidePullbackShape.diagramIsoWideCospan
      (WidePullbackShape.wideCospan Y (fun _ : Fin (p + 1) => V) (fun _ => f) ⋙ yoneda))
end


