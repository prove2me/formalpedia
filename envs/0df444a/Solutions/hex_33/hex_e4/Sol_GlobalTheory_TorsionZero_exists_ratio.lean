-- Prove2me | solution 1 for GlobalTheory.TorsionZero.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:14:23.129751+00:00
-- url     : https://prove2.me/submissions/934302e5-db5a-414f-b2b5-25bf2998048e

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_c0.hex_93.Thm_GlobalTheory_TorsionZero_gr_eq_gs
import Theorems.hex_36.hex_91.Thm_GlobalTheory_TorsionZero_gr_res
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution {M : LB X} (s t : M.Sec) (V : X.Opens) (hV : V ≤ Out.nonzeroLocus t) :
    ∃ f : Γ(X, V), ∀ k (y : X) (hy : y ∈ V) (hk : y ∈ M.U k),
      gr y _ hk (s.f k) = gr y V hy f * gr y _ hk (t.f k) := by
  have hu : ∀ k (y : X), y ∈ V → y ∈ M.U k → IsUnit (gs (𝟙 X) y _ (t.f k)) := fun k y hy hk =>
    (mem_nonzeroLocus_iff_isUnit t hk).1 (hV hy)
  have hu' : ∀ k, IsUnit (resG X (inf_le_right : V ⊓ M.U k ≤ _) (t.f k)) := fun k =>
    X.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      have := hu k y hy.1 hy.2
      rw [← gr_eq_gs y _ hy.2, ← gr_res y inf_le_right hy] at this
      exact this
  choose u hu'' using fun k => (hu' k).exists_left_inv
  let a : ∀ k, Γ(X, V ⊓ M.U k) := fun k => resG X inf_le_right (s.f k) * u k
  have ha : ∀ k (y : X) (hy : y ∈ V ⊓ M.U k),
      gs (𝟙 X) y _ (s.f k) = gs (𝟙 X) y _ (a k) * gs (𝟙 X) y _ (t.f k) := fun k y hy => by
    rw [← gr_eq_gs y _ hy.2, ← gr_eq_gs y _ hy.2, ← gr_eq_gs y _ hy, ← gr_res y inf_le_right hy hy.2,
      ← gr_res y inf_le_right hy hy.2, ← map_mul, _root_.mul_assoc, hu'', _root_.mul_one]
  obtain ⟨f, hf, -⟩ := X.sheaf.existsUnique_gluing' (fun k => V ⊓ M.U k) V
    (fun k => homOfLE inf_le_left) (fun y hy => by
      obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus (hV hy)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, hy, hk⟩) a (fun k l => fn_ext fun y hy => by
      refine (gs_res (𝟙 X) y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 X) y inf_le_right hy _).symm)
      have e1 := ha k y hy.1
      rw [gs_compat s (𝟙 X) y hy.1.2 hy.2.2, gs_compat t (𝟙 X) y hy.1.2 hy.2.2, ha l y hy.2,
        mul_left_comm (gs (𝟙 X) y _ (a k))] at e1
      exact ((hu l y hy.1.1 hy.2.2).mul_right_cancel (Units.mul_right_inj _ |>.1 e1)).symm)
  refine ⟨f, fun k y hy hk => ?_⟩
  have hy' : y ∈ V ⊓ M.U k := ⟨hy, hk⟩
  have e2 : gr y V hy f = gs (𝟙 X) y _ (a k) :=
    (gr_res y inf_le_left hy' hy f).symm.trans ((congrArg (gr y _ hy') (hf k)).trans (gr_eq_gs _ _ _ _))
  exact (gr_eq_gs _ _ _ _).trans ((ha k y hy').trans (congrArg₂ (· * ·) e2.symm (gr_eq_gs _ _ _ _).symm))
end GlobalTheory.TorsionZero
