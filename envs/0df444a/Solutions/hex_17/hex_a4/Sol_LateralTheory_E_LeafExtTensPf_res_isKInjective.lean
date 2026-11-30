-- Prove2me | solution 1 for LateralTheory.E.LeafExtTensPf.res_isKInjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:55.250965+00:00
-- url     : https://prove2.me/submissions/1fd066e3-81ad-4b1e-abc3-f0ca737f1f82

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExtTensPf
namespace LateralTheory.E.LeafExtTensPf
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) : (res R F).IsKInjective := by
  unfold res; infer_instance
end LateralTheory.E.LeafExtTensPf
