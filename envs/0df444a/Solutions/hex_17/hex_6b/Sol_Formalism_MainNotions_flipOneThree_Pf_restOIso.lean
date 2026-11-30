-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.restOIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:27:43.342295+00:00
-- url     : https://prove2.me/submissions/d1af0d97-7caa-490a-b656-cded0f847070

import Definitions.hex_3e.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LpRingIndepOf
import Definitions.hex_ef.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_QuadraticBasis_FinalO
import Definitions.hex_b9.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestOIso
import Theorems.hex_dd.hex_89.Thm_Formalism_MainNotions_flipOneThree_Pf_QuadraticBasis_oIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : RestOIso := fun p n' R₁ R₂ φW =>
  QuadraticBasis.oIso p n' R₁.std.1.prime (by have := R₁.std.1.two_le; omega) R₁.W R₂.W R₁.O R₂.O R₁.jO R₂.jO R₁.w R₂.w
    R₁.std.1.p_unif R₂.std.1.p_unif R₁.std.1.res_card R₂.std.1.res_card R₁.std.1.eq_sum_herm_smul_frame_of_inW R₂.std.1.eq_sum_herm_smul_frame_of_inW
    R₁.std.1.finite R₂.std.1.finite R₁.std.1.complete_O R₂.std.1.complete_O R₁.std.1.w_sq R₂.std.1.w_sq
    R₁.std.2.1 R₂.std.2.1 R₁.std.2.2.1 R₂.std.2.2.1 φW
end Formalism.MainNotions.flipOneThree.Pf
