-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__generic_theta_of_weak_d3459f72a0b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:26.443455+00:00
-- url     : https://prove2.me/submissions/3e68a9b8-d95a-4fd8-821e-4ef5e69b8fc5

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
import Theorems.hex_db.hex_93.Thm_P2M_Formalism_MainNotions_BridgeLemma__gram_equiv_refl_07ba6d799cfe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A C : ℝ}
    (h : GenericThetaWeak D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C) : GenericThetaSublattice D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C := by
  intro hH F0 he hz Λ hΛ F' hT hg hR
  obtain ⟨a, b, c, _, d⟩ := h hH F0 he hz Λ hΛ _ hR F' hT hg (gram_equiv_refl D _)
  exact ⟨a, b, (le_of_eq c).trans d⟩
end Formalism.MainNotions.BridgeLemma₂
