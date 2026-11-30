-- Prove2me | solution 1 for GlobalTheory.TorsionZero.sec_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:41:29.173125+00:00
-- url     : https://prove2.me/submissions/4a1e0614-06fe-4e03-b868-70f72267aff1

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_c0.hex_93.Thm_GlobalTheory_TorsionZero_gr_eq_gs
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_TorsionZero_gr_injective
import Theorems.hex_b4.hex_f2.Thm_GlobalTheory_TorsionZero_genericPoint_mem
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}}
namespace GlobalTheory.TorsionZero
theorem _root_.solution [IsIntegral X] {M : LB X} (s t : M.Sec) (k : M.ι) (hk : genericPoint X ∈ M.U k)
    (h : gr _ _ hk (s.f k) = gr _ _ hk (t.f k)) : s = t := by
  have : s.f = t.f := funext fun j => fn_ext fun y hy => by
    have hj := genericPoint_mem hy
    rw [gr_eq_gs, gr_eq_gs] at h
    refine congrArg _ (gr_injective _ _ hj ?_)
    rw [gr_eq_gs, gr_eq_gs, gs_compat s (𝟙 X) (genericPoint X) hj hk,
      gs_compat t (𝟙 X) (genericPoint X) hj hk, h]
  obtain ⟨f, _⟩ := s
  obtain ⟨f', _⟩ := t
  obtain rfl : f = f' := this
  rfl
end GlobalTheory.TorsionZero
