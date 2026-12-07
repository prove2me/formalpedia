-- Prove2me | solution 1 for GlobalTheory.ModelSecExt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:54:03.096587+00:00
-- url     : https://prove2.me/submissions/44e098c0-38df-4d70-ae59-fc49305dac54

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_36.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeight
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroLocusSectionPullbackExtends
import Theorems.hex_83.hex_64.Thm_GlobalTheory_ModelSecExt_app_injective
import Theorems.hex_8f.hex_65.Thm_GlobalTheory_ModelSecExt_exists_extension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_PrimSec_app_cst
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_PrimSec_app_injective
import Theorems.hex_f2.hex_c3.Thm_GlobalTheory_PrimSec_app_rs
import Theorems.hex_70.hex_e3.Thm_GlobalTheory_PrimSec_exists_extension
import Theorems.hex_ca.hex_6d.Thm_GlobalTheory_PrimSec_exists_numerator
import Theorems.hex_f3.hex_20.Thm_GlobalTheory_PrimSec_loc_trans
import Theorems.hex_55.hex_da.Thm_GlobalTheory_PrimSec_mem_basicOpen_rs
import Theorems.hex_b1.hex_f4.Thm_GlobalTheory_PrimSec_rs_loc
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo
set_option autoImplicit false
noncomputable section
open GlobalTheory.PrimSec GlobalTheory.AbLaw GlobalTheory.ModelSecExt
namespace GlobalTheory.ModelSecExt
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : TrueGeo.Model Y) (B : LB M.X),
    B.IsLB → ∀ t : (B.pull M.j).Sec, ∃ s : B.Sec, ∀ y : Y.X,
      M.j y ∈ ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus s ↔ y ∈ ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus t := by
  intro F _ _ Y M B hB t
  haveI := M.ar.isIntegral
  haveI := M.ar.isNoetherian
  have hx : ∀ x : M.X, ∃ (i : B.ι) (W : M.X.Opens), IsAffineOpen W ∧ x ∈ W ∧ W ≤ B.U i := by
    intro x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (show x ∈ ⨆ i, B.U i from hB.cover ▸ trivial)
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      M.X.isBasis_affineOpens.exists_subset_of_mem_open hi (B.U i).isOpen
    exact ⟨i, W, hW, hxW, hWU⟩
  choose ci Wx hWa hxW hWle using hx
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x => (Wx x : Set M.X)) (fun x => (Wx x).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxW x⟩)
  choose π b hπ hb using fun x => exists_numerator M.pb (hWa x) (loc t (ci x) (hWle x))
  classical
  let c : 𝓞 F := ∏ x ∈ S, π x
  have hc : algebraMap (𝓞 F) F c ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Finset.prod_ne_zero_iff.2 fun x _ => hπ x
  have hb' : ∀ x ∈ S, ∃ b' : Γ(M.X, Wx x), (M.j.app (Wx x)).hom b' =
      cst Y.str (M.j ⁻¹ᵁ Wx x) (algebraMap (𝓞 F) F c) * loc t (ci x) (hWle x) := by
    intro x hxS
    refine ⟨cst M.p (Wx x) (∏ y ∈ S.erase x, π y) * b x, ?_⟩
    rw [map_mul, app_cst M.pb.w, hb, ← mul_assoc, ← map_mul, ← map_mul, Finset.prod_erase_mul _ _ hxS]
  choose! b' hb' using hb'
  have key : ∀ i, ∃ s : Γ(M.X, B.U i), (M.j.app (B.U i)).hom s =
      cst Y.str (M.j ⁻¹ᵁ B.U i) (algebraMap (𝓞 F) F c) * loc t i le_rfl := by
    intro i
    refine exists_extension M _ fun x hx => ?_
    obtain ⟨z, hzS, hxz⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ x))
    have hV : B.U i ⊓ Wx z ≤ B.U i := inf_le_left
    have hk : B.U i ⊓ Wx z ≤ B.U (ci z) := inf_le_right.trans (hWle z)
    refine ⟨B.U i ⊓ Wx z, hV, rs M.X (le_inf hV hk) (B.g i (ci z)).val * rs M.X inf_le_right (b' z), ⟨hx, hxz⟩, ?_⟩
    rw [map_mul, app_rs M.j (inf_le_right : B.U i ⊓ Wx z ≤ Wx z) (b' z), hb' z hzS, map_mul, rs_cst, rs_loc t (ci z) (hWle z) (inf_le_right : B.U i ⊓ Wx z ≤ Wx z), map_mul, rs_cst,
      rs_loc t i le_rfl hV,
      loc_trans t i (ci z) (le_rfl.trans hV) hk]
    ring
  choose s hs using key
  have hunit : ∀ W : Y.X.Opens, IsUnit (cst Y.str W (algebraMap (𝓞 F) F c)) := fun W =>
    (IsUnit.mk0 _ hc).map _
  refine ⟨⟨s, fun i k => ?_⟩, fun y => ?_⟩
  · apply app_injective M
    change (M.j.app _).hom (rs M.X inf_le_left (s i)) = (M.j.app _).hom (_ * rs M.X inf_le_right (s k))
    rw [map_mul, app_rs, app_rs, hs, hs, map_mul, map_mul, rs_cst, rs_cst,
      rs_loc t _ _ inf_le_left, rs_loc t _ _ inf_le_right, loc_trans t i k _ inf_le_right, rs_self]
    ring
  · have hmem : ∀ i, y ∈ M.j ⁻¹ᵁ B.U i →
        (M.j y ∈ M.X.basicOpen (s i) ↔ y ∈ Y.X.basicOpen (t.f (fun _ => i))) := by
      intro i hy
      change y ∈ M.j ⁻¹ᵁ M.X.basicOpen (s i) ↔ _
      rw [Scheme.preimage_basicOpen]
      change y ∈ Y.X.basicOpen ((M.j.app (B.U i)).hom (s i)) ↔ _
      rw [hs, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (hunit _)]
      exact ⟨fun h => (mem_basicOpen_rs _ _ hy).1 h.2, fun h => ⟨hy, (mem_basicOpen_rs _ _ hy).2 h⟩⟩
    constructor
    · intro h
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 h
      have hy : y ∈ M.j ⁻¹ᵁ B.U i := M.X.basicOpen_le (s i) hi
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨fun _ => i, (hmem i hy).1 hi⟩
    · intro h
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 h
      have hy : y ∈ M.j ⁻¹ᵁ B.U (k PUnit.unit) := Set.mem_iInter.1 (Y.X.basicOpen_le (t.f k) hk) PUnit.unit
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨k PUnit.unit, (hmem (k PUnit.unit) hy).2 hk⟩
end GlobalTheory.ModelSecExt
