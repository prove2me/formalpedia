-- Prove2me | solution 1 for P2M_GlobalTheory_isAffineHom_nonzeroLocus___91e9f6f802dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:02:17.653948+00:00
-- url     : https://prove2.me/submissions/4c7a318e-8914-448c-a1cf-51ac0f377c0d

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_nonzeroLocus_inf_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Y' Z : Scheme.{0}}
open LBGerm
variable {M : LB Y}
namespace GlobalTheory
theorem _root_.solution (hM : M.IsLB) (s : M.Sec) : IsAffineHom (nonzeroLocus s).ι := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y => ?_
  obtain ⟨k, hk⟩ := exists_chart hM y
  obtain ⟨W, hW, hy, hle⟩ := exists_isAffineOpen_mem_and_subset hk
  have hle' : W ≤ M.U k := hle
  refine ⟨W, hy, hW, ?_⟩
  rw [← (nonzeroLocus s).ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]
  have e : nonzeroLocus s ⊓ W = Y.basicOpen (resG Y hle' (s.f k)) := by
    rw [show Y.basicOpen (resG Y hle' (s.f k)) = W ⊓ Y.basicOpen (s.f k) from Y.basicOpen_res _ _,
      ← nonzeroLocus_inf_chart, inf_comm (nonzeroLocus s) (M.U k), ← inf_assoc, inf_eq_left.2 hle', inf_comm]
  rw [e]
  exact hW.basicOpen _
end GlobalTheory
