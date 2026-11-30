-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_pspace_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:18.98459+00:00
-- url     : https://prove2.me/submissions/8cd74ed4-379d-4023-977c-599c0dbbaeb0

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory GlobalTheory.ProjSpace
namespace GlobalTheory.ProjSpace
theorem _root_.solution (R : Type) [CommRing R] (N : ℕ) : IsProjOver (PSpace.str R N) :=
  ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
end GlobalTheory.ProjSpace
